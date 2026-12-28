module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Jump.Compress
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Jump.Window

/-! Remove close endpoints and endpoints with an abnormally small
average. The surviving weights are not renormalized. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Jump

open NonGaussian.Bridge StatisticalMechanics.PhaseDiagram Decay.Radial
open Scaling.Thermal Scaling.Thermal.Length
open NonGaussian (betaChi)

variable {β c ξ : ℝ} {s t L : ℕ} {z : Site} {D : Finset Site}

def close (s L t : ℕ) (z : Site) : Finset Site :=
  (box (3*s)).filter fun v => rad (v-z) < L*t

def keep (s L t : ℕ) (z : Site) (A g : Site → ℝ) : Finset Site :=
  (box (3*s)).filter fun v => L*t ≤ rad (v-z) ∧ g v ≤ A v

theorem split (s L t : ℕ) (z : Site) {A g : Site → ℝ}
    (ha : ∀ v, 0 ≤ A v) (hg : ∀ v, 0 ≤ g v) :
    (∑ v ∈ box (3*s), A v) ≤ (∑ v ∈ keep s L t z A g, A v) +
      (∑ v ∈ close s L t z, A v) + ∑ v ∈ box (3*s), g v := by
  rw [keep, close, Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun v _ => ?_
  by_cases h : rad (v-z) < L*t
  · rw [ite_eq_left h]
    exact le_add_of_le_of_nonneg
      (le_add_of_nonneg_left (ite_nonneg (ha v) le_rfl)) (hg v)
  by_cases he : g v ≤ A v
  · rw [ite_eq_left (And.intro (not_lt.mp h) he)]
    exact le_add_of_le_of_nonneg
      (le_add_of_nonneg_right (ite_nonneg (ha v) le_rfl)) (hg v)
  rw [ite_eq_right (fun hu => he hu.2), ite_eq_right h, zero_add, zero_add]
  exact (lt_of_not_ge he).le

/-- The amount of ordinary endpoint mass left after both deletions. -/
theorem remaining (hβ : β ∈ Set.Ioc 0 betaChi) (hz : z ∈ box (2*s))
    (hξ : 0 ≤ ξ) (hu : ξ * (127:ℝ)^3 ≤ c/8)
    {A : Site → ℝ} (ha : ∀ v, 0 ≤ A v)
    (he : (c/2 * X β s) * D.card ≤ ∑ v ∈ box (3*s), A v)
    (hn : (∑ v ∈ close s L t z, A v) ≤ (c/8 * X β s) * D.card) :
    (c/4 * X β s) * D.card ≤
      ∑ v ∈ keep s L t z A (fun v => ξ * D.card * guide β z v), A v := by
  have hh := split s L t z ha
    (g := fun v => ξ * D.card * guide β z v) (fun v => mul_nonneg
      (mul_nonneg hξ (Nat.cast_nonneg _)) (guide_pos hβ z v).le)
  have h := mul_le_mul_of_nonneg_left (guide_sum hβ hz)
    (mul_nonneg hξ (Nat.cast_nonneg (α := ℝ) D.card))
  have h₂ := mul_le_mul_of_nonneg_right hu
    (mul_nonneg (positive hβ s).le (Nat.cast_nonneg (α := ℝ) D.card))
  rw [← Finset.mul_sum] at hh
  linarith only [h,h₂,hh,he,hn]

theorem guide_upper (hβ : β ∈ Set.Ioc 0 betaChi)
    {i v : Site} (hi : i-z ∈ box (3*t)) (hv : 6*t ≤ rad (v-z)) :
    spinTwoPoint (XY.freeState β) (v-i) ≤ guide β z v := by
  obtain ⟨a,ha⟩ := exists_rad (v-i)
  refine ((free_regular hβ).le_axial _ a).trans ((free_regular hβ).axial_antitone ?_)
  have he := rad_add_le (v-i) (i-z)
  rw [sub_add_sub_cancel] at he
  have ht := mem_box_iff.mp hi
  omega

variable {I E : Type} [Fintype I] [Fintype E]
    (G : NonGaussian.Bridge.Graph I E) (q : I → ℝ) (P : Site → I)

def total (D : Finset Site) (v : Site) : ℝ :=
  ∑ i ∈ D, response G q (P i) (P v)

theorem total_nonneg (D : Finset Site) (v : Site) : 0 ≤ total G q P D v :=
  Finset.sum_nonneg fun _ _ => response_nonneg ..

theorem near_sum (hβ : β ∈ Set.Ioc 0 betaChi)
    (hz : ∀ i ∈ D, i-z ∈ box (3*t))
    (hh : ∀ i ∈ D, ∀ v ∈ box (3*s),
      response G q (P i) (P v) ≤ 2 * spinTwoPoint (XY.freeState β) (v-i)) :
    (∑ v ∈ close s L t z, total G q P D v) ≤ 2 * X β ((L+3)*t) * D.card := by
  unfold total
  rw [Finset.sum_comm, mul_comm, ← nsmul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_le_sum fun i hi => ?_
  change _ ≤ 2 * ∑ x ∈ box ((L+3)*t), spinTwoPoint (XY.freeState β) x
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum_of_injOn (fun v => v-i)
    (fun _ _ _ _ hv => sub_left_inj.mp hv) ?_ (fun v hv => hh i hi v (Finset.mem_filter.mp hv).1)
    (fun _ _ _ => mul_nonneg zero_le_two ((free_regular hβ).nonneg _))
  refine Finset.image_subset_iff.mpr fun v hv => mem_box_iff.mpr ?_
  have ht := mem_box_iff.mp (hz i hi)
  have he := rad_add_le (v-z) (-(i-z))
  rw [rad_neg, ← sub_eq_add_neg, sub_sub_sub_cancel_right] at he
  rw [add_mul]
  have hr := (Finset.mem_filter.mp hv).2
  omega

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Jump
end
