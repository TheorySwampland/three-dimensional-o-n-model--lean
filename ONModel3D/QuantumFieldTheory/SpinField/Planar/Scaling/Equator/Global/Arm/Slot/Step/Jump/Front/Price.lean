module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Slot.Step.Jump.Front.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Slot.Step.Jump.Front.Cost
import Mathlib.Tactic.Linarith

/-! # From a widened row estimate to the finite band price

The two root contributions are combined before the enlargement.
Only the vertical depth error depends on the disk excess. -/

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

theorem reverse_total (hb : SiteBound S b) (hg : Measurable g) (R e r : ℝ) :
    IntegrableOn (fun t => total S R g (-t) r) (Ioo (-e) e) := by
  have hu : Measurable (fun p : ℝ × ℝ => (-p.1,p.2)) :=
    measurable_fst.neg.prodMk measurable_snd
  have hh := (measurable_density S R hg).comp hu
  simp only [Function.comp_def,Function.uncurry] at hh
  exact (on_rectangle (f := fun t => density S R g (-t)) hh
    (fun _ _ => TwoSided.inside_bound hb _ _) e r).integral_prod_left

theorem action_le (hs : StripEntropy S b) (he : ExteriorMonotone S)
    (hR : 0 < R) (h : 0 < e) (hg : Simple R e g)
    (hu : ∀ t ∈ Ioo (-e) e, total S R g t (3*R/2) +
      total S R (turn g) (-t) (3*R/2) ≤ C) :
    action S R e g + action S R e (turn g) ≤ 2*e*C := by
  rw [action_eq hs.site hg,action_eq hs.site hg.turn,
    ← reflect h (fun t => total S R (turn g) t R),
    ← integral_add (integrable_total hs.site hg.measurable R e R)
      (reverse_total hs.site hg.turn.measurable R e R)]
  have hi := (integrable_total hs.site hg.measurable R e R).add
    (reverse_total hs.site hg.turn.measurable R e R)
  refine (integral_mono_ae hi (integrable_const C) ?_).trans_eq ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact (widen hs he hR hg t).trans (hu t ht)
  rw [setIntegral_const,Real.volume_real_Ioo,max_eq_left (by linarith : 0 ≤ e - -e),
    smul_eq_mul]
  ring

theorem finite_le (hs : StripEntropy S b) (h : Test F) :
    F.reading S ≤ action S F.R F.e (graph F) + action S F.R F.e (turn (graph F)) +
      24*(F.e/F.R)*excess S (2*F.R) (16*F.R) := by
  have hh := (limit hs h.width h.positive (simple h)).add
    (limit hs h.width h.positive (simple h).turn)
  refine ge_of_tendsto (hh.add_const _) ?_
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop
    (8*F.R)] with n hn
  have hu := Depth.error hs h hn
  rw [value_eq hs.translate h hn] at hu
  exact sub_le_iff_le_add'.mp hu

theorem price_le (hs : StripEntropy S b) (he : ExteriorMonotone S) (h : Test F)
    (hu : ∀ t ∈ Ioo (-F.e) F.e, total S F.R (graph F) t (3*F.R/2) +
      total S F.R (turn (graph F)) (-t) (3*F.R/2) ≤ C/F.R) :
    F.reading S ≤ (2*C + 24*excess S (2*F.R) (16*F.R))*(F.e/F.R) := by
  refine (finite_le hs h).trans ((add_le_add
    (action_le hs he h.width h.positive (simple h) hu) le_rfl).trans_eq ?_)
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Slot.Step.Jump.Front
end
