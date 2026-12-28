module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Local.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Local.Flat

/-! Reindex windows through a local coordinate chart. Only sites in the
panel are used in the comparison, including when the graph is larger. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Local

open MeasureTheory Filter NonGaussian Bridge
open Prediction (region mem_region region_mono)
open Height.Wave (Space)
open Long.Cone.State (Window place)
open Long.Cone.Full (place_shift box_zero window_volume)
open Long.Cone.Order (Medium)
open Arrival
open scoped Topology ENNReal

variable {S : Arrival} {M n : ℕ} {ρ : ℝ} {f : Space → ℝ}

theorem window_sum (h : S.Ready M n) (hM : 16 ≤ M) (hf : Window f ρ)
    (hρ : ρ < 16) (J : Site → ℝ) :
    ∑ x : S.I, f (place n S.o (S.loc x))*J (S.loc x-S.o) =
      ∑ z ∈ box (16*2^n), f (place n 0 z)*J z := by
  let D := region S.o (16*2^n)
  have he : D ⊆ region S.o (M*2^n) := region_mono _ (Nat.mul_le_mul_right _ hM)
  have hi : Set.InjOn S.P (D : Set Site) := fun x hx y hy hxy =>
    (h.right x (he hx)).symm.trans ((congrArg S.loc hxy).trans (h.right y (he hy)))
  have hr : ρ ≤ (↑(16:ℕ):ℝ) := by norm_num; exact hρ.le
  rw [← Finset.sum_subset (Finset.subset_univ (D.image S.P)) fun x _ hx => by
    have hn : S.loc x-S.o ∉ box (16*2^n) := fun hx' => hx (Finset.mem_image.mpr
      ⟨_,mem_region.mpr hx',h.left x (he (mem_region.mpr hx'))⟩)
    rw [place_shift,box_zero hf hr hn,zero_mul],Finset.sum_image hi]
  have heq : D = (box (16*2^n)).image (S.o+·) := rfl
  rw [heq,Finset.sum_image fun _ _ _ _ hxy => add_left_cancel hxy]
  refine Finset.sum_congr rfl fun z hz => ?_
  have hz' : S.o+z ∈ D := Finset.mem_image.mpr ⟨z,hz,rfl⟩
  rw [h.right _ (he hz'),place_shift,add_sub_cancel_left]

theorem window_close (hs : S.Ready M n) (hM : 16 ≤ M) (hf : Window f ρ)
    (hρ : ρ < 16) {T : S.I → ℝ} {J : Site → ℝ} {e : ℝ}
    (h : ∀ x ∈ S.panel n, |T x-J (S.loc x-S.o)| ≤ e) :
    |∑ x : S.I, f (place n S.o (S.loc x))*T x -
        ∑ z ∈ box (16*2^n), f (place n 0 z)*J z| ≤
      e*∑ z ∈ box (16*2^n), f (place n 0 z) := by
  have h₁ := window_sum hs hM hf hρ J
  have h₂ := window_sum hs hM hf hρ fun _ => 1
  simp only [mul_one] at h₂
  rw [← h₁,← h₂,← Finset.sum_sub_distrib,Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ => ?_)
  rw [← mul_sub,abs_mul,abs_of_nonneg (hf.nonneg _),mul_comm]
  by_cases hx : ‖place n S.o (S.loc x)‖ ≤ ρ
  · exact mul_le_mul_of_nonneg_right (h x (place_panel hρ hx)) (hf.nonneg _)
  · rw [hf.outside _ (not_le.mp hx),mul_zero,mul_zero]

theorem window_upper (hs : S.Ready M n) (hM : 16 ≤ M) (hf : Window f ρ)
    (hρ : ρ < 16) {T : S.I → ℝ} {J : Site → ℝ} {e : ℝ}
    (h : ∀ x ∈ S.panel n, T x-J (S.loc x-S.o) ≤ e) :
    (∑ x : S.I, f (place n S.o (S.loc x))*T x) -
        ∑ z ∈ box (16*2^n), f (place n 0 z)*J z ≤
      e*∑ z ∈ box (16*2^n), f (place n 0 z) := by
  have h₁ := window_sum hs hM hf hρ J
  have h₂ := window_sum hs hM hf hρ fun _ => 1
  simp only [mul_one] at h₂
  rw [← h₁,← h₂,← Finset.sum_sub_distrib,Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ => ?_
  rw [← mul_sub,mul_comm]
  by_cases hx : ‖place n S.o (S.loc x)‖ ≤ ρ
  · exact mul_le_mul_of_nonneg_right (h x (place_panel hρ hx)) (hf.nonneg _)
  · rw [hf.outside _ (not_le.mp hx),mul_zero,mul_zero]

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}

theorem count_box (hν : IsFreeBoundaryState betaChi ν) (hs : S.Ready M n)
    (hM : 16 ≤ M) (hρ : ρ < 16) :
    (((medium hν n S hs.nonneg).within ρ).card:ℝ) ≤
      32^3*(medium hν n S hs.nonneg).volume := by
  have hsub : ((medium hν n S hs.nonneg).within ρ : Finset S.I) ⊆ S.panel n :=
    fun x hx => place_panel (S := S) (v := n) (x := x) hρ
      ((medium hν n S hs.nonneg).mem_within.mp hx)
  rw [hs.panel_eq hM] at hsub
  refine (Nat.cast_le.mpr ((Finset.card_le_card hsub).trans Finset.card_image_le)).trans_eq ?_
  change _ = 32^3 * ((2:ℝ)^n)^3
  rw [Relative.Probe.frame,Relative.block,Encounter.cube_card,pow_add]
  push_cast
  ring

theorem riemann_box {v : ℕ → ℕ} {T : ℕ → Arrival} {𝒰 : Filter ℕ}
    (hv : Tendsto v 𝒰 atTop) (hs : ∀ i, (T i).Ready M (v i))
    (hM : 16 ≤ M) (hf : Window f ρ) (hρ : ρ < 16) :
    Tendsto (fun i => (∑ y : (T i).I, f (place (v i) (T i).o ((T i).loc y))) /
      ((2:ℝ)^(v i))^3) 𝒰 (𝓝 (∫ x, f x)) := by
  have hr : ρ ≤ (↑(16:ℕ):ℝ) := by norm_num; exact hρ.le
  have h (i : ℕ) := window_sum (hs i) hM hf hρ fun _ => 1
  simp only [mul_one] at h
  simp_rw [h]
  exact (window_volume tendsto_id hf hr).comp hv

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Local
end
