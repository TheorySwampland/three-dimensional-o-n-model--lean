module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Transit.Protect
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Marks.Price

/-! Replace the sum of the occupation times of a finite set by a
single nonnegative word kernel. One primitive pays for a time mark
at each occurrence, also in the presence of a terminal reading. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Transit

open MeasureTheory Finset
open NonGaussian.Threshold (betaChi_pos)
open NonGaussian.Bridge NonGaussian.Bridge.Chain
open NonGaussian.Relative (clock)
open scoped ENNReal

variable {Λ : Finset Site} (a b : ↥Λ)
local notation "G" => freeGraph betaChi_pos.le Λ

def payment (f : Site → ↥Λ) (A : Finset Site) : Kernel ↥Λ :=
  fun w => ∑ x ∈ A, Marks.atSite (f x) (bare G a b) w

theorem payment_act {q : ↥Λ → ℝ} (f : Site → ↥Λ) (A : Finset Site)
    (hq : ∀ x ∈ A, q (f x) = 1) {F : Reading ↥Λ} (hm : Measurable F) :
    act (payment a b f A) F q =
      act (bare G a b) (fun r => ∑ x ∈ A, spend (f x) 1 F r) q := by
  rw [Marks.act_sum _ _ (f := fun x => spend (f x) 1 F)
    (fun _ _ => measurable_spend _ _ hm)]
  unfold act payment
  simp only [sum_mul]
  rw [Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable)]
  refine sum_congr rfl fun x hx => ?_
  change act (Marks.atSite (f x) (bare G a b)) F q =
    act (bare G a b) (spend (f x) 1 F) q
  rw [Marks.atSite_eq _ _ hm,timed,hq x hx]

theorem payment_law {q : ↥Λ → ℝ} (hn : 0 ≤ q) (hu : q ≤ 1)
    (f : Site → ↥Λ) (A : Finset Site) (hq : ∀ x ∈ A, q (f x) = 1)
    {F : Reading ↥Λ} (hm : Measurable F)
    {W : History ↥Λ → ℝ} (hw : ∀ h, 0 ≤ W h)
    (he : ∀ h : History ↥Λ, 0 ≤ h 0 → h 0 ≤ 1 → F (h 0) = ENNReal.ofReal (W h))
    (hi : Integrable (fun h => (clock f).spent A h * W h) (Marked.law G q a b)) :
    act (payment a b f A) (Z G * F) q = Z G q *
      ENNReal.ofReal (∫ h, (clock f).spent A h * W h ∂Marked.law G q a b) := by
  let R : Reading ↥Λ := fun r => ∑ x ∈ A, spend (f x) 1 F r
  have hr : Measurable R := measurable_fun_sum _ fun _ _ => measurable_spend _ _ hm
  have hp : (fun r => ∑ x ∈ A, spend (f x) 1 (Z G * F) r) = Z G * R := by
    funext r
    simp only [Pi.mul_apply,R,spend,mul_sum]
    exact sum_congr rfl fun _ _ => mul_left_comm ..
  rw [payment_act _ _ _ _ hq ((measurable_Z _).mul hm),hp,bare_act _ hr,
    Marked.law_total _ _ _ _ hr,ofReal_integral_eq_lintegral_ofReal hi
      (.of_forall fun h => mul_nonneg ((clock f).nonneg _ _) (hw h))]
  refine congrArg (_ * ·) (lintegral_congr_ae ?_)
  filter_upwards [Marked.law_bound G a b hn] with h hh
  have hh' := hh.2.trans hu
  rw [ENNReal.ofReal_mul ((clock f).nonneg _ _),NonGaussian.Relative.Clock.spent,
    ENNReal.ofReal_sum_of_nonneg (fun i _ => ((clock f).bound i h).1),sum_mul]
  refine sum_congr rfl fun x _ => ?_
  change spend (f x) 1 F (h 0) = ENNReal.ofReal (Occupation.time (f x) h) * _
  rw [spend,he h hh.1 hh',Occupation.time_eq hh.1 hh']

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Transit
end
