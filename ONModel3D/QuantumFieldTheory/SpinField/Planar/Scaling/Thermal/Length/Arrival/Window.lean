module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Arrival.Relay
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Density
import ONModel3D.QuantumFieldTheory.SpinField.Critical.Probe

/-! Every row of the remaining free graph is dominated by the
same-temperature infinite-volume kernel. The resulting window
comparison is uniform even in the ratio of the two window radii. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Arrival

open Critical NonGaussian.Bridge StatisticalMechanics.PhaseDiagram
open Critical.Drop (axial)
open NonGaussian (betaChi)
open NonGaussian.Threshold (boxDensity)
open scoped InnerProductSpace

variable {β D c : ℝ} {Λ : Finset Site} {q : ↥Λ → ℝ} {s t : ℕ} {z : Site}
  {F : Site → ↥Λ}

theorem response_le (hb : 0 ≤ β) (hq : q ≤ 1) (a b : ↥Λ) :
    response (freeGraph hb Λ) q a b ≤ spinTwoPoint (XY.freeState β) (b.val - a.val) := by
  refine (response_mono _ hq _ _).trans ?_
  have he := four_le_free hb a a b a
  rw [four,Sector.residual_one,XY.Current.monomial_mul,XY.Current.monomial_mul] at he
  simp only [XY.Current.monomial_single,pow_one,mul_div_mul_right_eq_div] at he
  rw [response_one,← integral_spin_inner_eq (XY.freeState_stationary hb) a.val b.val]
  simpa only [fourPoint,XY.inner_eq,mul_div_mul_right_eq_div] using he

theorem row_bound (hb : β ∈ Set.Ioc 0 betaChi) (hq : q ≤ 1)
    (hf : ∀ x ∈ box t, (F x).val = z+x) (x : Site) (hx : x ∈ box t) :
    (∑ y ∈ box t, response (freeGraph hb.1.le Λ) q (F x) (F y)) ≤ X β (2*t) := by
  refine Finset.sum_le_sum_of_injOn (fun y => y-x)
    (fun _ _ _ _ h => sub_left_inj.mp h) ?_ (fun y hy => ?_)
    (fun y _ _ => (free_regular hb).nonneg y)
  · intro w hw
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hw
    exact sub_mem_double_box hy hx
  · have h := response_le hb.1.le hq (F x) (F y)
    rwa [hf x hx,hf y hy,add_sub_add_left_eq_sub] at h

theorem row_size (hb : β ∈ Set.Ioc 0 betaChi) (hs : 1 ≤ s) (ht : s ≤ t) :
    X β (2*t) / (box t).card ≤ 4 * slidingConstant * boxDensity (XY.freeState β) s := by
  have hr := free_regular hb
  have hχ := positive hb (2*t)
  have hx := positive hb s
  have hs' : 0 < (s : ℝ) := Nat.cast_pos.mpr hs
  have ht' : 0 < (t : ℝ) := Nat.cast_pos.mpr (hs.trans ht)
  have hcard : (t : ℝ)^3 ≤ (box t).card := by exact_mod_cast cube_le_card_box t
  have hscale := sliding_of_reflection hr.reflection hr.symmetric hr.nonneg hs
    (show s ≤ 2*t by omega)
  rw [Nat.cast_mul,Nat.cast_two] at hscale
  calc
    _ ≤ X β (2*t) / (t : ℝ)^3 := div_le_div_of_nonneg_left hχ.le (by positivity) hcard
    _ = 4 / (t : ℝ) * (X β (2*t) / (2*(t : ℝ))^2) := by field_simp; norm_num
    _ ≤ 4 / (s : ℝ) * (slidingConstant * (X β s / (s : ℝ)^2)) :=
      mul_le_mul (div_le_div_of_nonneg_left (by norm_num) hs' (Nat.cast_le.mpr ht))
        hscale (by positivity) (by positivity)
    _ = _ := by
      change _ = _ * (X β s / (s : ℝ)^3)
      field_simp

theorem window_bound (hb : β ∈ Set.Ioc 0 betaChi) (hq : q ≤ 1)
    (hf : ∀ x ∈ box t, (F x).val = z+x) (hs : 1 ≤ s) (ht : s ≤ t) :
    window (freeGraph hb.1.le Λ) q (box t) F ≤
      4 * slidingConstant * boxDensity (XY.freeState β) s := by
  have hv : 0 < ((box t).card : ℝ) := Nat.cast_pos.mpr
    (Finset.card_pos.mpr ⟨0,by simp [mem_box_norm]⟩)
  calc
    _ ≤ (((box t).card : ℝ)^2)⁻¹ * ∑ _x ∈ box t, X β (2*t) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum (row_bound hb hq hf)) (by positivity)
    _ = X β (2*t) / (box t).card := by
      rw [Finset.sum_const,nsmul_eq_mul]
      field_simp
    _ ≤ _ := row_size hb hs ht

theorem of_density (hd : Density D c) (hc : 0 < c)
    (hb : β ∈ Set.Icc (betaChi / 2) betaChi) (hq : q ≤ 1)
    (hf : ∀ x ∈ box t, (F x).val = z+x) (hs : 1 ≤ s) (ht : s ≤ t)
    (hm : (s : ℝ) * m β ≤ D) :
    window (freeGraph (in_band hb).1.le Λ) q (box t) F ≤
      (4 * slidingConstant / c) * axial (XY.freeState β) s := by
  have hC := slidingConstant_pos
  refine (window_bound (in_band hb) hq hf hs ht).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hd β hb s hs hm) (by positivity))
  rw [← mul_assoc,div_mul_cancel₀ _ hc.ne']

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Arrival
