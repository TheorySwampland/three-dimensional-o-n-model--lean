module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Slot.Step.Jump.Front.Boundary
public import UniqueCFT.Entropy.Repair.Tie
import Mathlib.Tactic.Linarith

/-! # Infinite-depth limit of a single advanced section

At each root a tied translated site would lie on one of two
fixed lines. This removes ties without any regularity assumption
on the jump. The cut entropy differences then converge to the
lattice integral of the intermediate front. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Slot.Step.Jump.Front

open MeasureTheory Set Filter
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep

variable {S : Finset Sweep.Site → ℝ} {b r v w l ε : ℝ} {z : ℂ}

open Buffer

variable {d : Side} {p : Pole} {c C D : ℝ}

variable {R e x y t u : ℝ} {F : Frame} {g : ℝ → ℝ}

open TwoSided (history Untied)

theorem simple_untied (hg : Simple R e g) : Untied (moving R e g) (mark g) := by
  obtain ⟨η,c,_,_,h⟩ := hg
  filter_upwards with z
  filter_upwards [ae_avoid_line z 1 0 (-mark g z) (.inl one_ne_zero),
    ae_avoid_line z 1 0 (c-mark g z) (.inl one_ne_zero)] with a h₁ h₂ i hi _ ht
  let w := z + rotation a (embed i)
  have h₁' : w.re ≠ -mark g z := by simpa [w] using h₁ i hi
  have h₂' : w.re ≠ c-mark g z := by simpa [w] using h₂ i hi
  change g w.im - w.re = mark g z at ht
  rw [h] at ht
  split at ht
  · exact h₁' (by linarith only [ht])
  exact h₂' (by linarith only [ht])

theorem sweep_union (hR : 0 < R) (he : 0 < e) (g : ℝ → ℝ) :
    lane R g (-e) ∪ moving R e g = lane R g e := by
  ext z
  simp only [Set.mem_union,lane,moving,translate,mark,mem_ofPred_eq,mem_Ico]
  grind

theorem sweep_disjoint (R e : ℝ) (g : ℝ → ℝ) :
    Disjoint (moving R e g) (lane R g (-e)) := by
  refine disjoint_left.mpr fun z hz hm => ?_
  have ht := hm.2
  rw [translate,ite_eq_left hz.1] at ht
  have hy := hz.2.1
  unfold mark at hy
  linarith only [ht,hy]

theorem sweep_history (hR : 0 < R) (hz : z ∈ moving R e g) :
    history (moving R e g) (lane R g (-e)) (mark g) z =
      lane R g (mark g z) := by
  ext v
  have h₁ := hz.2.1
  have h₂ := hz.2.2
  simp only [history,Set.mem_union,lane,moving,translate,mem_ofPred_eq,mem_Ico]
  unfold mark at *
  grind

def action (S : Finset Sweep.Site → ℝ) (R e : ℝ) (g : ℝ → ℝ) :=
  ∫ z in moving R e g, TwoSided.inside S (lane R g (mark g z)) z

theorem limit (hs : StripEntropy S b) (hR : 0 < R) (he : 0 < e) (hg : Simple R e g) :
    Tendsto (fun n : ℕ => change S R e g n) atTop (𝓝 (action S R e g)) := by
  have hh := Flux.tendsto_sweep hs.submod hs.translate hs.site (window_moving hg)
    (measurable_lane R hg.measurable (-e)) (sweep_disjoint ..)
    (measurable_mark hg.measurable) (simple_untied hg)
    (show lane R g (-e) ∪ moving R e g ⊆ Flux.window (2*R) by
      rw [sweep_union hR he]
      exact fun _ hx => hx.1)
  have hi : Tendsto (fun n : ℕ => (n,n)) atTop atTop := by
    refine tendsto_atTop.mpr fun p => ?_
    filter_upwards [eventually_ge_atTop (max p.1 p.2)] with n hn
    exact ⟨(le_max_left ..).trans hn,(le_max_right ..).trans hn⟩
  have ha : (∫ z in moving R e g,
      TwoSided.inside S (history (moving R e g) (lane R g (-e)) (mark g) z) z) =
      action S R e g := by
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem (window_moving hg).measurable] with z hz
    rw [sweep_history hR hz]
  rw [ha,sweep_union hR he] at hh
  simpa only [Function.comp_def,Flux.exhaust,Flux.cost,change,sectionCost] using hh.comp hi

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Slot.Step.Jump.Front
end
