# simulator_C: build of the simulator and of every component test.
#
#   make            build/sim, the simulator
#   make tests      every test program under build/tests/
#   make test       run the tests that need no Lean toolchain (every component on its own)
#   make test-<component>   one component test, e.g. make test-network
#   make V=1 ...    full compiler commands, and every check of a test instead of failures and totals
#   make clean
#
# Each component and sub-component has a source directory and a test_<component>.c
# with its own main().
# A component's library sources are all the .c files of its directory except test_*.c, main.c and
# *_glue.c (the two glue files are compiled into protocol libraries, not into the simulator).
# Each test links only the components it names below, which is what keeps the components decoupled.

CC ?= cc
CFLAGS ?= -O2 -g
WARN := -Wall -Wextra -Wshadow -Wstrict-prototypes -Wmissing-prototypes -Werror=implicit-function-declaration
ALL_CFLAGS := -std=c11 -D_GNU_SOURCE $(WARN) -Isrc $(CFLAGS)
LDLIBS := -lm -ldl

B := build

# Short build lines, and tests that print only their failures and totals. `make V=1` shows the full
# commands and every check.
ifeq ($(V),1)
Q :=
say =
TEST_ENV :=
else
Q := @
say = @echo "  $(1)"
TEST_ENV := T_QUIET=1
endif

# library sources of a component directory
lib = $(foreach f,$(sort $(wildcard $(1)/*.c)),$(if $(filter test_% main.c %_glue.c,$(notdir $(f))),,$(f)))

SRC_common    := $(call lib,src/common)
SRC_config    := $(call lib,src/configuration_loader)
SRC_package   := $(call lib,src/protocol_layer/package)
SRC_driver    := $(call lib,src/protocol_layer/driver)
SRC_adversary := $(call lib,src/adversary)
SRC_network   := $(call lib,src/resource_models/network)
SRC_size      := $(call lib,src/resource_models/size)
SRC_compute   := $(call lib,src/resource_models/compute)
SRC_func      := $(call lib,src/resource_models/functionality)
SRC_workload  := $(call lib,src/scenario_layer/workload)
SRC_scenario  := $(call lib,src/scenario_layer/scenario)
SRC_observers := $(call lib,src/observers)
SRC_scheduler := $(call lib,src/simulator_core/scheduler)
SRC_node      := $(call lib,src/simulator_core/node_runtime)
SRC_engine    := $(call lib,src/simulator_core/engine)
SRC_stats     := $(call lib,src/statistics)
SRC_report    := $(call lib,src/reporting)
SRC_runner    := $(call lib,src/runner)

SRC_models := $(SRC_network) $(SRC_size) $(SRC_compute) $(SRC_func) $(SRC_workload) $(SRC_scenario)
SRC_core   := $(SRC_scheduler) $(SRC_node) $(SRC_engine)
SRC_all    := $(SRC_common) $(SRC_config) $(SRC_package) $(SRC_driver) $(SRC_adversary) $(SRC_models) \
              $(SRC_observers) $(SRC_core) $(SRC_stats) $(SRC_report) $(SRC_runner)

# objects of a list of library sources; the package builder also needs the embedded glue sources
objs = $(patsubst src/%.c,$(B)/obj/%.o,$(1)) $(if $(filter src/protocol_layer/package/package.c,$(1)),$(B)/obj/gen/glue_embed.o)

.PHONY: all tests test clean
all: $(B)/sim $(B)/realnode

$(B)/obj/%.o: src/%.c
	@mkdir -p $(dir $@)
	$(call say,CC    $<)
	$(Q)$(CC) $(ALL_CFLAGS) -MMD -MP -c $< -o $@

# The sources of the glue (the part of the driver that is compiled into every protocol library) are
# embedded into the simulator, which writes them out when it builds a package.
GLUE_SRC := src/protocol_layer/driver/lean_glue.c src/protocol_layer/driver/glue.h src/protocol_layer/driver/sim_abi.h
$(B)/gen/glue_embed.c: $(GLUE_SRC)
	@mkdir -p $(dir $@)
	@for f in $(GLUE_SRC); do \
	  n=$$(basename $$f | tr '.' '_'); \
	  echo "const unsigned char glue_embed_$$n[] = {"; \
	  od -An -v -tu1 $$f | sed 's/[0-9][0-9]*/&,/g'; \
	  echo "0};"; \
	  echo "const unsigned long glue_embed_$${n}_len = sizeof glue_embed_$$n - 1;"; \
	done > $@
$(B)/obj/gen/glue_embed.o: $(B)/gen/glue_embed.c
	@mkdir -p $(dir $@)
	$(call say,CC    $<)
	$(Q)$(CC) -std=c11 $(CFLAGS) -c $< -o $@

# A node for real-network validation: the driver and functionality rules.
# This target does not include the simulation engine or its resource models.
$(B)/realnode: $(B)/obj/realnet/realnode.o $(call objs,$(SRC_common) $(SRC_driver) $(SRC_func))
	@mkdir -p $(dir $@)
	$(call say,LINK  $@)
	$(Q)$(CC) $(ALL_CFLAGS) -rdynamic -o $@ $^ $(LDLIBS)

$(B)/sim: $(call objs,$(SRC_all)) $(B)/obj/runner/main.o
	@mkdir -p $(dir $@)
	$(call say,LINK  $@)
	$(Q)$(CC) $(ALL_CFLAGS) -rdynamic -o $@ $^ $(LDLIBS)

# ---- tests -------------------------------------------------------------------------------------
# $(1) name   $(2) directory of test_<name>.c   $(3) library sources it links
# $(4) additional native build prerequisites
UNIT_TESTS :=
define TEST_RULE
$(B)/tests/test_$(1): $(B)/obj/$(patsubst src/%,%,$(2))/test_$(1).o $(call objs,$(3))
	@mkdir -p $$(dir $$@)
	$$(call say,LINK  $$@)
	$$(Q)$$(CC) $$(ALL_CFLAGS) -rdynamic -o $$@ $$^ $$(LDLIBS)
.PHONY: test-$(1)
test-$(1): $(B)/tests/test_$(1) $(4)
	@echo "== test_$(1)"
	$$(Q)$$(TEST_ENV) SIM_BIN=$$(B)/sim $(B)/tests/test_$(1)
UNIT_TESTS += $(1)
endef

$(eval $(call TEST_RULE,common,src/common,$(SRC_common)))
$(eval $(call TEST_RULE,configuration_loader,src/configuration_loader,$(SRC_common) $(SRC_config)))
$(eval $(call TEST_RULE,resource_models,src/resource_models,$(SRC_common) $(SRC_network) $(SRC_size) $(SRC_compute) $(SRC_func)))
$(eval $(call TEST_RULE,network,src/resource_models/network,$(SRC_common) $(SRC_network)))
$(eval $(call TEST_RULE,size,src/resource_models/size,$(SRC_common) $(SRC_size)))
$(eval $(call TEST_RULE,compute,src/resource_models/compute,$(SRC_common) $(SRC_compute)))
$(eval $(call TEST_RULE,functionality,src/resource_models/functionality,$(SRC_common) $(SRC_func)))
$(eval $(call TEST_RULE,scenario_layer,src/scenario_layer,$(SRC_common) $(SRC_workload) $(SRC_scenario)))
$(eval $(call TEST_RULE,workload,src/scenario_layer/workload,$(SRC_common) $(SRC_workload)))
$(eval $(call TEST_RULE,scenario,src/scenario_layer/scenario,$(SRC_common) $(SRC_scenario)))
$(eval $(call TEST_RULE,adversary,src/adversary,$(SRC_common) $(SRC_adversary) $(SRC_driver)))
$(eval $(call TEST_RULE,observers,src/observers,$(SRC_common) $(SRC_observers)))
$(eval $(call TEST_RULE,simulator_core,src/simulator_core,$(SRC_common) $(SRC_core) $(SRC_models) $(SRC_driver)))
$(eval $(call TEST_RULE,scheduler,src/simulator_core/scheduler,$(SRC_common) $(SRC_scheduler)))
$(eval $(call TEST_RULE,node_runtime,src/simulator_core/node_runtime,$(SRC_common) $(SRC_node) $(SRC_driver)))
$(eval $(call TEST_RULE,engine,src/simulator_core/engine,$(SRC_common) $(SRC_core) $(SRC_models) $(SRC_driver)))
$(eval $(call TEST_RULE,statistics,src/statistics,$(SRC_common) $(SRC_stats)))
$(eval $(call TEST_RULE,reporting,src/reporting,$(SRC_common) $(SRC_stats) $(SRC_report)))
$(eval $(call TEST_RULE,protocol_layer,src/protocol_layer,$(SRC_common) $(SRC_package) $(SRC_driver)))
$(eval $(call TEST_RULE,package,src/protocol_layer/package,$(SRC_common) $(SRC_package)))
$(eval $(call TEST_RULE,driver,src/protocol_layer/driver,$(SRC_common) $(SRC_driver),$(B)/tests/libtoyglue.so))
$(eval $(call TEST_RULE,runner,src/runner,$(SRC_all),$(B)/sim $(B)/tests/libtoyglue.so))
$(eval $(call TEST_RULE,system,src/test,$(SRC_all),$(B)/sim $(B)/tests/libtoyglue.so))
$(eval $(call TEST_RULE,realnet,src/realnet,$(SRC_common),$(B)/sim $(B)/realnode))
# A protocol library that needs no Lean: the toy protocol behind the glue interface of the driver.
$(B)/tests/libtoyglue.so: src/protocol_layer/driver/toy_glue.c src/protocol_layer/driver/glue.h
	@mkdir -p $(dir $@)
	$(call say,LINK  $@)
	$(Q)$(CC) $(ALL_CFLAGS) -fPIC -shared -o $@ $<

tests: $(foreach t,$(UNIT_TESTS),$(B)/tests/test_$(t))
test: $(foreach t,$(UNIT_TESTS),test-$(t))
	@echo "all unit tests passed"
clean:
	rm -rf $(B)

-include $(shell find $(B)/obj -name '*.d' 2>/dev/null)
