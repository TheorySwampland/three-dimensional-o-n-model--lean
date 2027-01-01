module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Ancestor.Advance.Panel
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Truncate the exact reverse equation to a prescribed inner panel at exponential accuracy. -/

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
open Real (exp exp_add exp_pos)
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

open Recovery.Letter (Word)
open Posterior (crop Envelope)
open Update.Ring (Step)

variable (hr : Update.Ring.Physical ν η)
    (ht : ∀ᶠ s in l, ∀ i < 2*R s, Step ν hc (q s i) (q s (i+1)) η)

set_option maxHeartbeats 1300000 in
include b hr ht in
theorem reverse_bound (k : ℕ) :
    ∃ t P : ℕ, 2 ≤ t ∧ ∃ c > (0:ℝ), ∀ γ > (0:ℝ), ∃ C > (0:ℝ), ∀ᶠ s in l,
      ∀ x, ‖x‖ ≤ 1 → ∀ i < 2*R s, ∀ {n M : ℕ} (hn : n ≤ M) (hm : M ≤ S s),
      P*(1+n) ≤ M → ∀ {g : Word A n → Direction} {E : ℝ}, 0 < E →
      Posterior.Envelope (q s i) k t E g →
      |coeff k (panel_read hκ hq F s x i (hn.trans hm) g) -
        coeff k (panel_read hκ hq F s x (i+1) hm
          (Posterior.reverse hκ hq hc Y F s x i hn g))| ≤
        C*discount γ (i-R s)*exp (-(c*M))*E := by
  obtain ⟨r,a,ha,hu⟩ := common_cost b k
  have ha' := lt_of_lt_of_le (by decide : 0 < 2) ha
  obtain ⟨t,_,P,ht',ρ,hρ,hv⟩ := Posterior.series b hr ht k r ha'
  refine ⟨t,P,ht',ρ/2,half_pos hρ,fun γ hγ => ?_⟩
  obtain ⟨B,hB,hu⟩ := hu (γ/2) (half_pos hγ)
  obtain ⟨C,hC,hv⟩ := hv (γ/2) (half_pos hγ)
  let L := ((k:ℝ)+1)*C*B*(2^a*Reverse.mass a (ρ/2))
  have hL : 0 ≤ L := by
    have := Reverse.mass_nonneg a (ρ/2)
    have := zero_le_one.trans hB
    unfold L
    positivity
  refine ⟨L+1,by positivity,?_⟩
  filter_upwards [ht,hu,hv,law_step b k] with s ht hu hv he x hx i hi n M hn hm hM g E hE hg
  let I := (i:ℤ) - R s
  have hp := discount_pos (γ/2) I
  have hb := one_le_mul_of_one_le_of_one_le hB (discount_one (half_pos hγ).le I)
  refine (local_error hc hκ (hq s) (Y s x) (F s x) i (ht i hi).push
    (he x i hi) ha' hb (show 0 < C*discount (γ/2) I*E by positivity)
    (half_pos hρ) (hu x hx i hi) hn hm g ?_).trans ?_
  · intro j hj _ h
    have hh := (hv x hx i hi (Nat.le_succ_of_le h) hE.le hg).2 h
      (Nat.le_succ j) (hM.trans hj)
    rw [show 2*(ρ/2) = ρ by ring]
    rw [mul_right_comm (C*discount (γ/2) I) E]
    exact hh
  have heq : discount γ I = discount (γ/2) I * discount (γ/2) I := by
    rw [discount,discount,← exp_add]
    congr 1
    ring
  change _ ≤ (L+1)*discount γ I*exp (-(ρ/2*M))*E
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (show L ≤ L+1 from le_add_of_nonneg_right zero_le_one) (discount_pos γ I).le)
      (exp_pos _).le) hE.le)
  rw [heq]
  unfold L
  exact le_of_eq (by ring)

end Advance


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor
end
