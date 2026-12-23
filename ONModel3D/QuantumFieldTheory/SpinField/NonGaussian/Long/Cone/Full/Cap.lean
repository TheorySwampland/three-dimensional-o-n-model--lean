module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Full.Bound

/-! Eventual size of the two bounds for short legs. The leg follows the magnetic profile, and the marked pair follows the one mark formula of the free state after a mean over a small window. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Full

open MeasureTheory Filter
open Bridge Threshold State State.Arrival Long.Cone.Flow
open Bridge.Chain.Lattice (vertex vertex_nonneg)
open Harmonic (Limit.Joint)
open Height.Wave (Space)
open scoped Topology
variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {η r s t α j m : ℝ} {v : ℕ → ℕ} {n : ℕ}
  {f g w : Space → ℝ} {U : Space → ℝ} {𝒰 : Filter ℕ}

theorem axial_pos (hν : IsFreeBoundaryState betaChi ν) (n : ℕ) : 0 < axial ν n :=
  Harmonic.Pair.positive hν .magnetic _

theorem leg_cap (h : Limit.Joint ν η atTop v) (hη : 0 ≤ η) (hg : Window g s) (hs : s ≤ (8:ℕ))
    (hj : (∫ x, g x * lift (green ν v) x) < j) :
    ∀ᶠ i in atTop, ∑ z ∈ box (8*2^(v i)), g (place (v i) 0 z) * twoPoint ν z ≤
      j * (((2:ℝ)^(v i))^3 * axial ν (2^(v i))) := by
  filter_upwards [(window_green h hη hg hs).eventually_lt_const hj] with i hi
  exact ((div_lt_iff₀ (mul_pos (by positivity) (axial_pos h.free _))).mp hi).le

theorem sum_site {F : Site → ℝ} {T S : Finset Site} (hF : ∀ x, 0 ≤ F x) (hS : ∀ x ∉ S, F x = 0)
    (z : Site) : ∑ y ∈ T, F (y+z) ≤ ∑ x ∈ S, F x := by
  have h := sum_move (Λ := T) hF hS (-z)
  simp only [sub_neg_eq_add] at h
  rwa [Finset.sum_coe_sort T fun y => F (y+z)] at h

theorem place_add (n : ℕ) (x y : Site) : place n 0 (x+y) = place n 0 x + place n 0 y := by
  ext i
  rw [PiLp.add_apply,place_flat,place_flat,place_flat,sub_zero,sub_zero,sub_zero,Pi.add_apply,
    Int.cast_add,add_div]

/-- The marked pair at the origin, bounded by its mean over the window w. -/
theorem pair_mean (hν : IsFreeBoundaryState betaChi ν) (hw : ∀ x, 0 ≤ w x) (hg : ∀ x, 0 ≤ g x)
    (hf : Window f s) (hs : s ≤ (8:ℕ)) (h : ∀ z, w z ≠ 0 → ∀ y, g y ≤ f (y+z)) (n : ℕ) :
    (∑ y ∈ box (8*2^n), ∑ z ∈ box (8*2^n), g (place n 0 y) * g (place n 0 z) * vertex ν y z 0) *
        (∑ z ∈ box (8*2^n), w (place n 0 z)) ≤ 2 * crossing ν n w f f := by
  let F (x z y y' : Site) := f (place n 0 y) * f (place n 0 y') * vertex ν y y' x
  rw [Finset.mul_sum,crossing,Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ => ?_
  by_cases h0 : w (place n 0 x) = 0
  · simp [h0]
  have hn (y z : Site) : 0 ≤ f (place n 0 y) * f (place n 0 z) * vertex ν y z x :=
    mul_nonneg (mul_nonneg (hf.nonneg _) (hf.nonneg _)) (vertex_nonneg hν ..)
  have h₁ (y z : Site) : g (place n 0 y) * g (place n 0 z) * vertex ν y z 0 ≤
      f (place n 0 (y+x)) * f (place n 0 (z+x)) * vertex ν (y+x) (z+x) x := by
    have hv := vertex_shift hν x y z 0
    rw [add_zero,add_comm x,add_comm x] at hv
    rw [hv,place_add,place_add]
    exact mul_le_mul_of_nonneg_right (mul_le_mul (h _ h0 _) (h _ h0 _) (hg _) (hf.nonneg _))
      (vertex_nonneg hν ..)
  have h₂ : ∑ y ∈ box (8*2^n), ∑ z ∈ box (8*2^n), g (place n 0 y) * g (place n 0 z) * vertex ν y z 0 ≤
      ∑ y ∈ box (8*2^n), ∑ z ∈ box (8*2^n), f (place n 0 y) * f (place n 0 z) * vertex ν y z x := by
    refine (Finset.sum_le_sum fun y _ => Finset.sum_le_sum fun z _ => h₁ y z).trans ?_
    refine (Finset.sum_le_sum fun y _ => sum_site (S := box (8*2^n))
      (F := fun z => f (place n 0 (y+x)) * f (place n 0 z) * vertex ν (y+x) z x) (fun z => hn _ _)
      (fun z hz => by rw [box_zero hf hs hz,mul_zero,zero_mul]) x).trans ?_
    exact sum_site (F := fun y => ∑ z ∈ box (8*2^n), f (place n 0 y) * f (place n 0 z) * vertex ν y z x)
      (fun y => Finset.sum_nonneg fun z _ => hn _ _)
      (fun y hy => Finset.sum_eq_zero fun z _ => by rw [box_zero hf hs hy,zero_mul,zero_mul]) x
  refine (mul_le_mul_of_nonneg_right h₂ (hw _)).trans_eq ?_
  simp only [Finset.sum_mul,Finset.mul_sum]
  exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun z _ => by ring

theorem pair_cap (h : Limit.Joint ν η atTop v) (h𝒰 : 𝒰 ≤ atTop) (hF : Free ν v 𝒰 U α)
    (hw : Window w 8) (hw₀ : 0 < ∫ x, w x) (hg : ∀ x, 0 ≤ g x) (hf : Window f 8)
    (hh : ∀ z, w z ≠ 0 → ∀ y, g y ≤ f (y+z)) (hm : 2 * joined U α [w] f f < m * ∫ x, w x) :
    ∀ᶠ i in 𝒰, ∑ y ∈ box (8*2^(v i)), ∑ z ∈ box (8*2^(v i)),
      g (place (v i) 0 y) * g (place (v i) 0 z) * vertex ν y z 0 ≤
        m * (((2:ℝ)^(v i))^6 * axial ν (2^(v i)) * Qualification.amplitude ν (2^(v i))) := by
  have h₁ := (hF w f f hw hf hf).const_mul 2
  have h₂ := ((window_volume h.grows hw (L := 8) (by norm_num)).mono_left h𝒰)
  have h₃ := (h₂.const_mul m).sub h₁
  filter_upwards [h₃.eventually_const_lt (sub_pos.mpr hm),h₂.eventually_const_lt hw₀] with i h₃ h₂
  have hV : 0 < ((2:ℝ)^(v i))^3 := by positivity
  have hA := axial_pos h.free (2^(v i))
  have hB := Qualification.amplitude_pos h.free (2^(v i))
  have hp := pair_mean h.free hw.nonneg hg hf (by norm_num) hh (v i)
  have hW := (div_pos_iff_of_pos_right hV).mp h₂
  refine le_of_mul_le_mul_right (hp.trans ?_) hW
  have hs : (0:ℝ) < 2^(v i) := by positivity
  have hu : 0 < ((2:ℝ)^(v i))^9 * (axial ν (2^(v i)) * Qualification.amplitude ν (2^(v i))) := by positivity
  have hl := mul_le_mul_of_nonneg_right (sub_pos.mp h₃).le hu.le
  rw [mul_assoc 2,div_mul_cancel₀ _ hu.ne'] at hl
  refine hl.trans_eq ?_
  field_simp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Full
end
