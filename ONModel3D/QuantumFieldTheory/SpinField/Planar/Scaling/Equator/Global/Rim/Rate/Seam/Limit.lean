module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Rim.Definition
public import UniqueCFT.Entropy.Mutual.ExteriorDecay
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Linarith

/-! A fixed-window exterior estimate averaged over positions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rim.Rate.Seam

open MeasureTheory Set Filter
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open Arm.Slot.Step.Jump

variable {S : Finset Sweep.Site → ℝ} {M r : ℝ} {A : Set ℂ}

private theorem escape (ω : Circle × ℂ) :
    Tendsto (fun l : ℝ => sites ω (Flat.room l l)) atTop atTop := by
  refine tendsto_atTop.2 fun K => ?_
  have h : ∀ᶠ l : ℝ in atTop, ∀ z ∈ K, z ∈ sites ω (Flat.room l l) := by
    refine (eventually_all_finset K).mpr fun i _ => ?_
    filter_upwards [eventually_gt_atTop |(position ω i).re|,
      eventually_gt_atTop |(position ω i).im|] with l hx hy
    exact (mem_sites (Flat.window_room ..).bounded).mpr ⟨hx,hy⟩
  exact h.mono fun _ hl _ hz => hl _ hz

private theorem two (hs : StripEntropy S M) {U V : Finset Sweep.Site} (h : U ⊆ V) :
    ‖S U + S V - S (V \ U)‖ ≤ 2*S U := by
  have ha := hs.submod U (V \ U)
  rw [Finset.union_sdiff_of_subset h] at ha
  rw [Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr (hs.triangle _ _ h))]
  linarith only [ha,hs.nonneg (U ∩ (V \ U))]

/-- The reading against the entire outside vanishes in increasing squares. -/
theorem decay (hs : StripEntropy S M) (he : ExteriorDecay S)
    (ha : Sweep.Window A) (hi : A ⊆ Flat.room r r) :
    Tendsto (fun l : ℝ => exteriorCost S A (Flat.room l l)) atTop (𝓝 0) := by
  let f (l : ℝ) (ω : Circle × ℂ) :=
    S (sites ω A) + S (sites ω (Flat.room l l)) - S (sites ω (Flat.room l l \ A))
  have h₁ := integrable_sites S ha
  have h₂ (l : ℝ) := integrable_sites S (Flat.window_room l l)
  have h₃ (l : ℝ) := integrable_sites S ((Flat.window_room l l).sdiff ha)
  have hf (l : ℝ) : Integrable (f l) Sweep.law := ((h₁.add (h₂ l)).sub (h₃ l))
  have hb (l : ℝ) : exteriorCost S A (Flat.room l l) = ∫ ω, f l ω ∂Sweep.law := by
    rw [exteriorCost,Sweep.average,Sweep.average,Sweep.average]
    rw [← integral_add' h₁ (h₂ l),← integral_sub' (h₁.add (h₂ l)) (h₃ l)]
    rfl
  simp_rw [hb]
  have ht : Tendsto (fun l : ℝ => ∫ ω, f l ω ∂Sweep.law) atTop
      (𝓝 (∫ _ω, (0:ℝ) ∂Sweep.law)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun ω => 2*S (sites ω A)) (.of_forall fun l => (hf l).aestronglyMeasurable)
      ?_ (h₁.const_mul 2) ?_
    · filter_upwards [eventually_ge_atTop r] with l hl
      refine .of_forall fun ω => ?_
      unfold f
      rw [sites_sdiff (Flat.window_room ..).bounded ha.bounded]
      have h : A ⊆ Flat.room l l :=
        fun z hz => ⟨(hi hz).1.trans_le hl,(hi hz).2.trans_le hl⟩
      exact two hs (sites_mono (Flat.window_room ..).bounded h ω)
    refine .of_forall fun ω => ?_
    unfold f
    simp_rw [sites_sdiff (Flat.window_room ..).bounded ha.bounded]
    exact (he (sites ω A)).comp (escape ω)
  simpa using ht

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rim.Rate.Seam
end
