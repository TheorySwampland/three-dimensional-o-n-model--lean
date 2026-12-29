module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Probe.Straight.Side.Head.Weight

/-! Truncation of the angular comparison. At finite depth a single term
contains the entire contact contribution with a vanishing coefficient. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Probe.Straight.Side.Head

open Filter MeasureTheory Set Real
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open UniqueCFT.Selection UniqueCFT.Selection.WingMotion
open Window.Pulse
open Potential (opening)

variable {S : Finset Sweep.Site → ℝ} {M β t z θ : ℝ}

theorem truncate (hs : StripEntropy S M) (hf : Inner.FlipInvariant S)
    (hz : exp z ≤ 1/2000000) (hb : β ∈ Ioc (0:ℝ) (1/1000000)) (m : ℕ) (t : ℝ) :
    smallCharge S β t ≤
      (∑ i ∈ Finset.range m, (1/2:ℝ)^i * slope S (opening z i/2) t) +
        (1/2:ℝ)^m * slope S 0 t := by
  let f := Inner.fullCharge S (exp t)
  let g (i : ℕ) := (Ioi (opening z i/2)).indicator f
  let J := Ioc 0 (β/4)
  have hu : β/4 ≤ 1 := by linarith only [hb.2]
  have hn : ∀ θ ∈ J, 0 ≤ f θ := fun _ hθ => charge_nonneg hs (exp_pos _)
    ⟨hθ.1,hθ.2.trans_lt (hu.trans_lt (by linarith only [pi_gt_three]))⟩
  have hi : IntegrableOn f J := charge_integrable hs _ _
  have hj := Sector.growth_integrable hu (Inner.measurable_fullCharge _ _) hi hn
  have hg (i : ℕ) : IntegrableOn (fun θ => (1/2:ℝ)^i * g i θ) J :=
    (hi.indicator measurableSet_Ioi).const_mul _
  have he : (∫ θ in J, f θ) ≤ slope S 0 t := by
    have hh := paid hs hf hb t (le_refl 0)
    refine le_trans (le_of_eq ?_) hh
    exact setIntegral_congr_fun measurableSet_Ioc fun θ hθ =>
      (indicator_of_mem (show θ ∈ Ioi 0 from hθ.1) _).symm
  have hp : ∀ᵐ θ ∂volume.restrict J, Sector.growth θ * f θ ≤
      (∑ i ∈ Finset.range m, (1/2:ℝ)^i * g i θ) + (1/2:ℝ)^m * f θ := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with θ hθ
    have he' := mul_le_mul_of_nonneg_right (cover hz ⟨hθ.1,hθ.2.trans hu⟩ m) (hn _ hθ)
    rw [add_mul,Finset.sum_mul] at he'
    refine he'.trans_eq (congrArg (· + (1/2:ℝ)^m * f θ) (Finset.sum_congr rfl ?_))
    intro i _
    unfold g
    by_cases ha : θ ∈ Ioi (opening z i/2) <;> simp [ha]
  have hsum := integrable_finsetSum (Finset.range m) (fun i _ => hg i)
  have hh := integral_mono_ae hj (hsum.add (hi.const_mul ((1/2:ℝ)^m))) hp
  rw [integral_add' hsum (hi.const_mul _),integral_finsetSum _ (fun i _ => hg i),
    integral_const_mul] at hh
  refine hh.trans (add_le_add (Finset.sum_le_sum ?_) (mul_le_mul_of_nonneg_left he (by positivity)))
  intro i _
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left (paid hs hf hb t (half_pos (show 0 < opening z i from exp_pos _)).le)
    (by positivity)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Probe.Straight.Side.Head
end
