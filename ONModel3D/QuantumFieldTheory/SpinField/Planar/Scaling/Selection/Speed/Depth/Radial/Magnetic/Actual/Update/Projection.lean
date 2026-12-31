module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Update.Symmetry
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Tier.Projection
import Mathlib.Tactic.Positivity

/-! Move the symmetry of an individual word coefficient through
expansion and the Reynolds projection at the receiving law. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Update

open Finset Reference Meet.Reading
open Recovery.Letter (Word)
open Recovery.Letter.Restart.Symmetry (Group3)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Chain.Scale.Report.Gain.Carrier.Tier (Symmetric Respects)
open Chain.Scale.Report.Gain.Carrier.Spin (carryWord)
open scoped Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {m : ℕ} {K : Channel (width m) A} {q z : Letters A} {β : Group3 →* Equiv.Perm A}
    {H : Layers A}

theorem project_word (hK : Respects β K) (hz : Symmetric β z) {s : ℕ} {f : Word A s → ℝ}
    (h : ∀ a y, f (carryWord β a s y) = f y) :
    hz.projection hK ((Hilbert.tests z).expand (box s) f) = (Hilbert.tests z).expand (box s) f := by
  have he (a : Group3) : (hz.action hK).operator a⁻¹ ((Hilbert.tests z).expand (box s) f) =
      (Hilbert.tests z).expand (box s) f := by
    rw [Meet.Restart.Layer.Cubic.operator_expand]
    apply congrArg _
    funext y
    rw [Function.comp_apply,hz.pattern hK,h]
  rw [hz.project]
  simp only [he,sum_const,card_univ,← Nat.cast_smul_eq_nsmul ℝ,smul_smul,
    inv_mul_cancel₀ (by positivity : (Fintype.card Group3:ℝ) ≠ 0),one_smul]

theorem potential_project [Nonempty A] (hc : Meet.Mixing.Interior K)
    (hq : ∀ S x, 0 < entries q S x) (hK : Respects β K)
    (hs : Symmetric β q) (hz : Symmetric β z) (h : Invariant β H) (s k : ℕ) :
    hz.projection hK ((Hilbert.tests z).expand (box s) (potential hc hq s k H)) =
      (Hilbert.tests z).expand (box s) (potential hc hq s k H) :=
  project_word hK hz (potential_carry hc hq hK hs h s k)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Update
