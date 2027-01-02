module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Unchanged.Radius
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Profile.Endpoint
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Choose one small radius at each record and verify all inverse estimates there, without using an inverse probability in the joint distribution. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Unchanged

open Finset Filter Real WordJet PowerSeries
open Profile (Panel base unitSeries)
open scoped Classical Topology

variable {A X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (T : Panel A) (g : T.Test → X → Direction) (q : T.Test → ℝ) (x : X)
    {Z B M H D E η ε : ℝ} {k r j d : ℕ}

structure Bounded (k : ℕ) (B H : ℝ) (o : T.Ω) : Prop where
  one : 1 ≤ H
  joint : testNorm k H⁻¹ (unitSeries (g (T.joint o)) x) ≤ 2
  leg : ∀ i ∈ T.legs, testNorm k H⁻¹ (T.leg g o i x) ≤ B
  margin : ∀ i ∈ T.legs, testNorm k H⁻¹ (unitSeries (g (T.marginal o i)) x)⁻¹ ≤ 2
  mixed : ∀ i ∈ T.legs, testNorm k H⁻¹
    (unitSeries (g (T.marginal o i)) x * referenceRoot (unitSeries (g (T.pair i)) x))⁻¹ ≤ 2
  pair : ∀ i ∈ T.legs, testNorm k H⁻¹ (unitSeries (g (T.pair i)) x)⁻¹ ≤ 2

variable (hg : ∀ f, Arm.Graded (g f)) (hq : T.Positive (base ∘ g)) (hp : T.Positive q)
local notation "W" => T.ordinary g q hg hq hp
local notation "t₀" => Arm.Ordinary.table W x

set_option maxHeartbeats 1300000 in
theorem bounded (he : base ∘ g = q)
    (hscore : ∀ o ∈ T.atoms, ∀ i ∈ T.legs, |T.score q o i| ≤ B)
    (k : ℕ) (o : T.Ω) (ho : o ∈ T.atoms) :
    Bounded T g x k (B+1) (8*(t₀).size k 1 o) o := by
  let H := (t₀).size k 1 o
  have hH : 1 ≤ H := (t₀).one_le_size k 1 o
  have hh := (t₀).density_size k 1 o
  rw [one_pow] at hh
  have hu (i : T.I) (hi : i ∈ T.legs) := leg_size ((t₀).leg_size k 1 o hi)
  refine ⟨one_le_mul_of_one_le_of_one_le (by norm_num) hH,?_,?_,?_,?_,?_⟩
  · exact (center hH hh (B := 1) (by
      rw [(t₀).normalized o ho,abs_one])).trans (by norm_num)
  · intro i hi
    have hz := T.start_score g q hg hq hp x o i
    rw [he] at hz
    exact center hH (hu i hi).2.2 ((congrArg abs hz).trans_le (hscore o ho i hi))
  · intro i hi
    exact invert ((t₀).leg o i).marginal
      ((near hH (hu i hi).1 ((t₀).leg o i).marginal).trans (by norm_num))
  · intro i hi
    exact invert_product hH (hu i hi).1 (hu i hi).2.1
      ((t₀).leg o i).marginal ((t₀).leg o i).root
  intro i hi
  have hh' := invert_product hH (hu i hi).2.1 (hu i hi).2.1
    ((t₀).leg o i).root ((t₀).leg o i).root
  rw [← referenceRoot_square (Profile.unit_zero (hg (T.pair i)) x)]
  exact hh'

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Unchanged
end
