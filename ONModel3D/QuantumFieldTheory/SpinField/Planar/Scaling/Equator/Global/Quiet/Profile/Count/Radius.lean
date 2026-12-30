module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Count.Flux
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Screen.Flow.First
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Each annulus of two neighboring cutoffs fits a single range of
prediction radii. The cell volume is included in the cutoff weights. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Count

open Set Stress.Fixed
open Current.Lattice.Sector (box_real)

def inner (R u : ℝ) := ⌊u/64 * R⌋₊

def dilation (R : ℝ) (j : Fin 3) (z : Site) := (z j : ℝ)/R

def volumeCost : ℝ := 27*32^3

structure Cut (R u : ℝ) (m : ℕ) (f : Site → ℝ) : Prop where
  support : ∀ z ∉ box m, f z = 0
  bound : ∀ z, f z ∈ Icc 0 (R^3)⁻¹
  core : ∀ z, ‖z‖ ≤ u*R → f z = (R^3)⁻¹
  exterior : ∀ z, 8*(u*R) ≤ ‖z‖ → f z = 0

variable {R u v W : ℝ} {m n : ℕ} {f g : Site → ℝ}

theorem inner_bounds (hu : 128 ≤ u*R) :
    1 ≤ inner R u ∧ (inner R u:ℝ) ≤ u/64*R ∧ u*R ≤ 128*(inner R u:ℝ) := by
  have h : 1 ≤ u/64*R := by linarith only [hu]
  refine ⟨Nat.le_floor (by simpa using h),Nat.floor_le (zero_le_one.trans h),?_⟩
  unfold inner
  linarith only [hu,Nat.lt_floor_add_one (u/64*R)]

theorem inner_outer (hu : 128 ≤ u*R) {z : Site} (hz : z ∈ annulus (inner R u)) :
    ‖z‖ ≤ 32*(u*R) := by
  have h := box_real.mp (mem_annulus.mp hz).1
  push_cast at h
  linarith only [h,(inner_bounds hu).2.1]

theorem dilation_bound (hR : 0 < R) (hu : 128 ≤ u*R) {z : Site}
    (hz : z ∈ annulus (inner R u)) (j : Fin 3) : |dilation R j z| ≤ 32*u := by
  rw [dilation,abs_div,abs_of_pos hR,div_le_iff₀ hR, mul_assoc]
  exact (show |(z j : ℝ)| ≤ ‖z‖ by
    simpa only [Int.norm_eq_abs] using norm_le_pi_norm z j).trans (inner_outer hu hz)

theorem Cut.gap (hf : Cut R u m f) (hg : Cut R v n g) (hR : 0 < R)
    (hu : 128 ≤ u*R) (hv : v ∈ Icc u (2*u)) :
    ∀ z ∉ annulus (inner R u), g z = f z := by
  intro z hz
  obtain ⟨_,h₁,h₂⟩ := inner_bounds hu
  rcases le_or_gt ‖z‖ (20*(inner R u:ℝ)) with h | h
  · have he : ‖z‖ ≤ u*R := by linarith only [hu,h₁,h]
    rw [hf.core z he,hg.core z (he.trans (mul_le_mul_of_nonneg_right hv.1 hR.le))]
  have he : (2048:ℝ)*inner R u < ‖z‖ := by
    have hn : z ∉ box (2048*inner R u) := fun hm => hz (mem_annulus.mpr ⟨hm,h⟩)
    rw [box_real,not_le] at hn
    push_cast at hn
    exact hn
  rw [hf.exterior z (by linarith only [hu,h₂,he]),
    hg.exterior z (by linarith only [h₂,he,mul_le_mul_of_nonneg_right hv.2 hR.le])]

theorem Cut.change (hf : Cut R u m f) (hg : Cut R v n g) (z : Site) :
    |(g-f) z| ≤ (R^3)⁻¹ := by
  rw [Pi.sub_apply]
  obtain ⟨h₁,h₂⟩ := hf.bound z
  obtain ⟨h₃,h₄⟩ := hg.bound z
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem volumeCost_pos : 0 < volumeCost := by unfold volumeCost; positivity

theorem annulus_volume (hR : 0 < R) (hu : 128 ≤ u*R) :
    ((annulus (inner R u)).card:ℝ) * (R^3)⁻¹ ≤ volumeCost * u^3 := by
  obtain ⟨hr,h₁,_⟩ := inner_bounds hu
  have hc := Nat.cast_le (α := ℝ) |>.mpr (Finset.card_le_card
    (show annulus (inner R u) ⊆ box (2048*inner R u) from Finset.sdiff_subset))
  have h := hc.trans (Gap.Screen.Flow.card_le (by omega : 0 < 2048*inner R u))
  push_cast at h
  rw [← div_eq_mul_inv,div_le_iff₀ (pow_pos hR 3)]
  refine h.trans ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    (by positivity : (0:ℝ) ≤ 2048*inner R u)
    (mul_le_mul_of_nonneg_left h₁ (by norm_num)) 3) (by norm_num)).trans_eq ?_)
  unfold volumeCost
  ring

theorem charge_le (hR : 0 < R) (hu : 128 ≤ u*R) (hW : 0 ≤ W)
    (hf : ∀ z ∈ annulus (inner R u), |f z| ≤ W * (R^3)⁻¹) (X : Observable) :
    charge (inner R u) f X ≤ volumeCost * u^3 * W * prediction X (inner R u) := by
  have hp := prediction_nonneg X (inner R u)
  refine (Finset.sum_le_sum (s := annulus (inner R u))
    (fun z hz => mul_le_mul_of_nonneg_right (hf z hz) hp)).trans ?_
  rw [Finset.sum_const,nsmul_eq_mul]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (annulus_volume hR hu) hW) hp)
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Count
end
