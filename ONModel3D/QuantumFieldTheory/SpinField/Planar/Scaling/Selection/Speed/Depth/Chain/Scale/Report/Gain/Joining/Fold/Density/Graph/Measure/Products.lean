module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Measure.Moment
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Measure.Aligned
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Measure.Priced
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Transport all moments of the old rings through a shared signed visit. The joint density and every leg retain their original physical normalization. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Measure

open Reference WordJet PowerSeries Finset
open Lag (replace replace_path replace_constant replace_mul line_zero)
open Arm (Graded)
open Profile (unitSeries unit_graded unit_zero path_mul path_inv path_root)
open scoped Classical

variable {A X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    {R : FormalMultilinearSeries ℝ X X} {f : X → Direction}
    {U V : ℤ → Expansion ℕ A X} {s j k s' j' : ℕ} {P : Profile.Panel A}
    {g : P.Test → X → Direction}

open Reconcile.Rebase (price)
open Real (exp)
variable {x : X} {r : ℕ} {B H ε : ℝ}

variable [Fintype A] {δ : ℝ}

theorem Aligned.priced (h : Aligned P U s j s' j' k R)
    (hp : ∀ o ∈ P.atoms, 0 ≤ Profile.base (Profile.test U s (-(j:ℤ)) (P.joint o)))
    (hr : 1 ≤ r) (hB : 1 ≤ B)
    (hprice : (directions X k).card * (price R k * exp (δ*j')) ≤ exp (ε*j))
    (ht : Priced P U s' j' k r B δ) :
    Priced P U s j k r B ε := by
  intro x hx S hS
  let p := fun o => Profile.base (Profile.test U s (-(j:ℤ)) (P.joint o))
  let f := fun o y => ∏ i ∈ S, P.leg (Profile.test U s' (-(j':ℤ))) o i y
  have h₀ : ∀ y, ‖y‖ ≤ 1 →
      ∑ o ∈ P.atoms, p o * testNorm k 1 (f o y)^r ≤ (exp (δ*j')*B^S.card)^r := by
    intro y hy
    simpa only [p,f,h.mass] using ht y hy S hS
  have hn (o : P.Ω) : testNorm k 1 (∏ i ∈ S, P.leg (Profile.test U s (-(j:ℤ))) o i x) =
      testNorm k 1 (replace R (f o) x) := by
    rw [Screen.norm_sum,Screen.norm_sum]
    refine sum_congr rfl fun d hd => ?_
    exact congrArg abs (h.product o S x d (mem_range_succ_iff.mp hd)).symm
  have hb := zero_le_one.trans hB
  simp_rw [hn]
  refine (moment R hr hp (by positivity) hx h₀).trans ?_
  have h₁ := Reconcile.Rebase.positive R k
  refine pow_le_pow_left₀ (by positivity) ?_ _
  rw [← mul_assoc (price R k),← mul_assoc]
  exact mul_le_mul_of_nonneg_right hprice (pow_nonneg hb _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Measure
end
