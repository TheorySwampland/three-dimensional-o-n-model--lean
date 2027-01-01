module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Posterior.Series
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Uniformize the output order and its support price before choosing the length scale. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor

open Finset PowerSeries WordJet WordJet.Refine WordJet.Shield
open scoped Classical

namespace Advance

open Filter Finset MeasureTheory NonGaussian Reference
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential
open Actual.Update (Layers central vary)
open Chain.Scale.Report.Gain.Carrier (Decays)
open scoped Classical

open Meet.Green (discount discount_pos discount_one)
open Meet.Reading (positive Hilbert)
open Recovery.Letter.Restart.Symmetry (Group3)
open Chain.Scale.Report.Gain.Carrier (advance)
open Chain.Scale.Report.Gain.Carrier.Feedback (summed)
open Actual.Jet (Fields Laws Solvers Engine Stage Tame input following layers factor_pos maximum maximum_pos factor_le)
open Selection.Speed.Depth.Radial.Magnetic.Word.Arm (Sampling)
open Real (exp)
open scoped RealInnerProductSpace Topology

variable {A X : Type} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [NormedAddCommGroup X] [NormedSpace ℝ X] {N m n k : ℕ}
    {K : Channel (width m) A} {κ r r₀ : ℝ}
    {β : Group3 →* Equiv.Perm A} {hc : Meet.Mixing.Interior K} {hκ : 0 < κ}
    {D : Detector A X} {hN : D.sites ⊆ box N} {u : ∀ n, Sampling X (n+1)}
    {q : ℕ → ℕ → Letters A} {hq : ∀ s i, Lower (q s i) κ} {hh : ∀ s i, Homogeneous (q s i)}
    {l : Filter ℕ} {R S : ℕ → ℕ} {hs : ∀ s, N ≤ S s}
    {Y V : Fields X q} {F T : Laws A X S} {w₀ w : Solvers q S X} {ξ : X}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {η : ℝ}

variable (b : Actual.Jet.Series l R β hc hκ hq hh D hN hs u w₀ r₀ Y F)

include b in
theorem common_cost (k : ℕ) :
    ∃ t a : ℕ, 2 ≤ t ∧ ∀ γ > (0:ℝ), ∃ C ≥ (1:ℝ), ∀ᶠ s in l, ∀ x, ‖x‖ ≤ 1 →
      ∀ i < 2*R s, ∀ j < k,
        Reverse.Cost (q s (i+1)) t a (C*discount γ (i-R s)) (F s x j (i+1)) := by
  induction k with
  | zero =>
    exact ⟨2,0,le_rfl,fun _ _ => ⟨1,le_rfl,.of_forall fun _ _ _ _ _ j hj =>
      (Nat.not_lt_zero j hj).elim⟩⟩
  | succ k ih =>
    obtain ⟨t,a,ht,hw⟩ := ih
    obtain ⟨t',a',_,hu⟩ := (b.stage k).tame b.built
    obtain ⟨δ,_,hu⟩ := hu 2 le_rfl
    refine ⟨max t t',max a a',ht.trans (le_max_left _ _),fun γ hγ => ?_⟩
    obtain ⟨C,hC,hv⟩ := hw γ hγ
    obtain ⟨B,hB,hu⟩ := hu γ hγ
    refine ⟨C+B,hC.trans (le_add_of_nonneg_right hB.le),?_⟩
    filter_upwards [hv,hu] with s hv hu x hx i hi j hj
    have hp := discount_pos γ ((i:ℤ)-R s)
    have hC₀ := zero_le_one.trans hC
    rw [add_mul]
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hj|rfl
    · exact (hv x hx i hi j hj).mono (mul_nonneg hC₀ hp.le)
        (le_max_left _ _) (le_max_left _ _)
        (le_add_of_nonneg_right (mul_nonneg hB.le hp.le))
    exact (hu x hx i hi).row.mono (mul_nonneg hB.le hp.le)
      (le_max_right _ _) (le_max_right _ _)
      (le_add_of_nonneg_left (mul_nonneg hC₀ hp.le))

end Advance


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor
end
