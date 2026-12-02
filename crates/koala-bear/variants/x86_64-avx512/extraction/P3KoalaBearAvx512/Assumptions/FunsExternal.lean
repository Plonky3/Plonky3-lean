-- [p3_koala_bear], variant x86_64-avx512: external functions.
--
-- Hand-written from hax's seed, `Extraction/FunsExternal_Template.lean`.
-- The generated code imports this module by name.
-- extract.sh fails if the regenerated template declares different names.
--
-- As in TypesExternal.lean, each external is bound to the portable model: the
-- derived impls of `KoalaBearParameters` and its `MontyParameters` constants are
-- P3KoalaBear's. The constants are `RustM` values here, since an opaque
-- associated constant is a computation in the generated code; each is `ok` of
-- the portable constant.
module

public import Aeneas
public import CoreModels
public import P3KoalaBear
public import P3KoalaBearAvx512.Extraction.Types

@[expose] public section
open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM ControlFlow Error

namespace p3_koala_bear_avx512

/-- [p3_koala_bear::koala_bear::{impl core::clone::Clone for p3_koala_bear::koala_bear::KoalaBearParameters}::clone]:
the portable model. -/
def koala_bear.KoalaBearParameters.Insts.CoreCloneClone.clone :
    koala_bear.KoalaBearParameters → RustM koala_bear.KoalaBearParameters :=
  p3_koala_bear.koala_bear.KoalaBearParameters.Insts.CoreCloneClone.clone

/-- [p3_koala_bear::koala_bear::{impl core::default::Default for p3_koala_bear::koala_bear::KoalaBearParameters}::default]:
the portable model. -/
def koala_bear.KoalaBearParameters.Insts.CoreDefaultDefault.default :
    RustM koala_bear.KoalaBearParameters :=
  p3_koala_bear.koala_bear.KoalaBearParameters.Insts.CoreDefaultDefault.default

/-- [p3_koala_bear::koala_bear::{impl core::fmt::Debug for p3_koala_bear::koala_bear::KoalaBearParameters}::fmt]:
the portable model (itself opaque, P3KoalaBear's `Assumptions/FunsExternal.lean`). As there,
the signature is CoreModels' `Debug::fmt`, without the template's back-function. -/
def koala_bear.KoalaBearParameters.Insts.CoreFmtDebug.fmt :
    koala_bear.KoalaBearParameters → core.fmt.Formatter →
      RustM ((core.result.Result Unit core.fmt.Error) × core.fmt.Formatter) :=
  p3_koala_bear.koala_bear.KoalaBearParameters.Insts.CoreFmtDebug.fmt

/-- [p3_koala_bear::koala_bear::{impl core::cmp::PartialEq<p3_koala_bear::koala_bear::KoalaBearParameters> for p3_koala_bear::koala_bear::KoalaBearParameters}::eq]:
the portable model. -/
def koala_bear.KoalaBearParameters.Insts.CoreCmpPartialEqKoalaBearParameters.eq :
    koala_bear.KoalaBearParameters → koala_bear.KoalaBearParameters → RustM Bool :=
  p3_koala_bear.koala_bear.KoalaBearParameters.Insts.CoreCmpPartialEqKoalaBearParameters.eq

/-- [p3_koala_bear::koala_bear::{impl core::hash::Hash for p3_koala_bear::koala_bear::KoalaBearParameters}::hash]:
the portable model. -/
def koala_bear.KoalaBearParameters.Insts.CoreHashHash.hash
    {__H : Type} (corehashHasherInst : core.hash.Hasher __H) :
    koala_bear.KoalaBearParameters → __H → RustM __H :=
  p3_koala_bear.koala_bear.KoalaBearParameters.Insts.CoreHashHash.hash corehashHasherInst

/-- [p3_koala_bear::koala_bear::{impl p3_monty_31::data_traits::MontyParameters for p3_koala_bear::koala_bear::KoalaBearParameters}::MONTY_MU]:
the portable constant. -/
def koala_bear.KoalaBearParameters.Insts.P3_monty_31Data_traitsMontyParameters.MONTY_MU :
    RustM Std.U32 :=
  ok p3_koala_bear.koala_bear.KoalaBearParameters.Insts.P3_monty_31Data_traitsMontyParameters.MONTY_MU

/-- [p3_koala_bear::koala_bear::{impl p3_monty_31::data_traits::MontyParameters for p3_koala_bear::koala_bear::KoalaBearParameters}::MONTY_BITS]:
the portable constant. -/
def koala_bear.KoalaBearParameters.Insts.P3_monty_31Data_traitsMontyParameters.MONTY_BITS :
    RustM Std.U32 :=
  ok p3_koala_bear.koala_bear.KoalaBearParameters.Insts.P3_monty_31Data_traitsMontyParameters.MONTY_BITS

/-- [p3_koala_bear::koala_bear::{impl p3_monty_31::data_traits::MontyParameters for p3_koala_bear::koala_bear::KoalaBearParameters}::PRIME]:
the portable constant. -/
def koala_bear.KoalaBearParameters.Insts.P3_monty_31Data_traitsMontyParameters.PRIME :
    RustM Std.U32 :=
  ok p3_koala_bear.koala_bear.KoalaBearParameters.Insts.P3_monty_31Data_traitsMontyParameters.PRIME

end p3_koala_bear_avx512
