-- [p3_koala_bear], variant x86_64-avx512: external types.
--
-- Hand-written from hax's seed, `Extraction/TypesExternal_Template.lean`.
-- The generated code imports this module by name.
-- extract.sh fails if the regenerated template declares different names.
--
-- The variant's run makes `koala_bear` opaque (`opaque` in crate.toml), so that
-- `KoalaBearParameters` is the type P3KoalaBear already models: the external is
-- bound to its portable counterpart here, not assumed. The binding is in the
-- variant's namespace, where the generated code looks first. The generated code
-- refers to the monty-31 variant's traits (`renames` in crate.toml), so this
-- module also brings P3Monty31Avx512 in.
module

public import Aeneas
public import CoreModels
public import P3KoalaBear
public import P3Monty31Avx512

@[expose] public section
open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc

namespace p3_koala_bear_avx512

/-- [p3_koala_bear::koala_bear::KoalaBearParameters]: the portable type. The struct
has the same definition on every target. -/
abbrev koala_bear.KoalaBearParameters : Type :=
  p3_koala_bear.koala_bear.KoalaBearParameters

end p3_koala_bear_avx512
