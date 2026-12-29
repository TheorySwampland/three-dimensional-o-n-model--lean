module

public import Mathlib.Algebra.Group.Defs
public import Mathlib.Basic.ExistsUnique
public import Mathlib.Logic.Equiv.Defs

/-! Unique completion and the three rectangle conditions on a four-coordinate support. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Frame

variable {A B C D : Type*}

/-- Every tuple of three coordinate values determines its missing value. -/
structure UniqueCompletion (R : A → B → C → D → Prop) : Prop where
  first : ∀ b c d, ∃! a, R a b c d
  second : ∀ a c d, ∃! b, R a b c d
  third : ∀ a b d, ∃! c, R a b c d
  fourth : ∀ a b c, ∃! d, R a b c d

/-- Every split into two pairs has the rectangle completion property. -/
structure Rectangular (R : A → B → C → D → Prop) : Prop where
  ab_cd : ∀ {a a' b b' c c' d d'},
    R a b c d → R a' b' c d → R a b c' d' → R a' b' c' d'
  ac_bd : ∀ {a a' b b' c c' d d'},
    R a b c d → R a' b c' d → R a b' c d' → R a' b' c' d'
  ad_bc : ∀ {a a' b b' c c' d d'},
    R a b c d → R a' b c d' → R a b' c' d → R a' b' c' d'

/-- All four slots may be identified with one commutative group. -/
structure Coordinates (R : A → B → C → D → Prop) where
  group : CommGroup D
  first : A ≃ D
  second : B ≃ D
  third : C ≃ D
  fourth : D ≃ D
  relates : letI : CommGroup D := group;
            ∀ a b c d, R a b c d ↔ first a * second b * third c * fourth d = 1

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Frame
end
