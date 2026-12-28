module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Geometry
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Estimate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Prediction.Lattice

/-! At each endpoint choose an integer cube by shrinking the
distance to the exact surface. At radius zero the spin norm alone
pays for the local prediction. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge

noncomputable section

open StatisticalMechanics StatisticalMechanics.PhaseDiagram Finset
open NonGaussian (betaChi)
open NonGaussian.Bridge (freeGraph response)
open NonGaussian.Bridge.Prediction (coord observedSites)
open StatisticalMechanics.LayerBridge.Capacity (splice)
open Thermal.Dose (arm)
open Window.Prediction (Profile)
variable {Λ S J : Finset Site} {c x : Site} {β C ν E : ℝ} {G : ℕ → ℝ}
    {r m : ℕ} {K : Type} [Fintype K]

def expense (C : ℝ) (m : ℕ) := (4*C*C)^8 * (2*(m:ℝ))^6

theorem expense_one (hc : 1 ≤ C) (hm : 2 ≤ m) : 1 ≤ expense C m := by
  have ht : (1:ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
  exact one_le_mul_of_one_le_of_one_le
    (one_le_pow₀ (one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (by norm_num) hc) hc))
    (one_le_pow₀ (one_le_mul_of_one_le_of_one_le (by norm_num) ht))

theorem cost_scale (h : Profile G C ν) (hr : 1 ≤ r) (hm : 2 ≤ m) (hx : x ∉ S) :
    (4 * C * G (room r m S x))^16 ≤
       expense C m ^ 2 * (G r ^ 2)^8 * root r S x ^ 168 := by
  have hu := h.sixteen (room_le r m S x)
  have hi := pow_le_pow_left₀ (by positivity) (room_ratio hr hm hx) 12
  rw [mul_pow]
  refine le_trans (mul_le_mul_of_nonneg_left hu (by positivity)) ?_
  have he := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hi (pow_nonneg
    (zero_le_one.trans h.one) 16)) (pow_nonneg (h.pos r).le 16)
  refine (mul_le_mul_of_nonneg_left he (by positivity)).trans_eq ?_
  rw [← root_power hr]
  unfold expense
  ring

theorem precision_room (h : Profile G C ν) (hm : 2 ≤ m) (hx : 0 < room r m S x)
    (hE : 0 ≤ E) (hs : 2 * E * C^2 ≤ Window.Prediction.Profile.tolerance C ν * m) :
    E / (((r:ℝ)+1)^3 * G r^2) ≤ Window.Prediction.Profile.precision G C ν (room r m S x) := by
  let s := room r m S x
  have ht : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hr := h.pos r
  have hu := h.pos s
  have he : ((s:ℝ)+1) / ((r:ℝ)+1) ≤ 2/(m:ℝ) := by
    rw [div_le_div_iff₀ (by positivity) ht]
    have hsm : (s:ℝ) * m ≤ r := by exact_mod_cast room_mul r m S x
    have hp : 1 ≤ (s:ℝ) := by exact_mod_cast (show 1 ≤ s from hx)
    linarith only [hsm,mul_le_mul_of_nonneg_right hp ht.le]
  have hmul := h.scale (show s ≤ r from room_le r m S x)
  unfold Window.Prediction.Profile.precision
  rw [div_le_div_iff₀ (by positivity) (by have := h.pos (room r m S x); positivity)]
  refine (mul_le_mul_of_nonneg_left hmul hE).trans ?_
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he (sq_nonneg C)) hE).trans ?_
  rw [← mul_div_assoc,← mul_div_assoc,div_le_iff₀ ht]
  linarith only [hs]

theorem cube_support (hr : 1 ≤ r) (hx : x ∈ move c (box (2*r)))
    (hv : move c (box (4*r)) ⊆ Λ) :
    move x (box (room r m S x + 1)) ⊆ Λ := by
  intro z hz
  apply hv
  rw [in_cube] at hx hz ⊢
  have hs : (room r m S x:ℝ) ≤ r := Nat.cast_le.mpr (room_le r m S x)
  have ht : 1 ≤ (r:ℝ) := by exact_mod_cast hr
  push_cast at hx hz ⊢
  linarith only [dist_triangle z x c,hx,hz,hs,ht]

theorem Channel.room_estimate (hβ : β ∈ Set.Icc 0 betaChi) (h : Profile G C ν)
    (ha : ∀ t : ℕ, arm betaChi (box t) 0 ≤ G t)
    (A : Channel ↥Λ K) (D : Finset ↥Λ) (hA : ∀ k, 0 ≤ A.amp k)
    (hE : 0 ≤ E)
    (he : ∀ x : ↥Λ, ∑ k ∈ univ.filter (fun k => A.atSite k = x), A.amp k^2 ≤
      E / (((r:ℝ)+1)^3 * G r^2))
    (hr : 1 ≤ r) (hm : 2 ≤ m) (hs : 2 * E * C^2 ≤ Window.Prediction.Profile.tolerance C ν * m)
    {a : ↥Λ} (hx : a.val ∉ S) (hi : a.val ∈ move c (box (2*r)))
    (hv : move c (box (4*r)) ⊆ Λ)
    (hD : ∀ y ∈ D, y.val ∉ move a.val (box (room r m S a.val))) (i : Fin 2) :
    A.estimate (freeGraph hβ.1 Λ) D (coord i a) 16 ≤
      expense C m ^ 2 * (G r ^ 2)^8 * root r S a.val ^ 168 := by
  refine le_trans ?_ (cost_scale h hr hm hx)
  refine A.estimate_bound _ _ (by decide : Even 16)
    (NonGaussian.Bridge.Prediction.coord_cont i a) (Channel.coord_bound i a) ?_
  intro ξ
  rcases (Nat.eq_zero_or_pos (room r m S a.val)) with ht|ht
  · have hd := NonGaussian.Bridge.Prediction.continuous_splice D
    have hF : Window.Prediction.Test (fun η => coord i a (splice D η ξ)) 1 :=
      ⟨((NonGaussian.Bridge.Prediction.coord_cont i a).comp
        (hd.comp (continuous_id.prodMk continuous_const))).measurable,fun _ => Channel.coord_bound ..⟩
    rw [ht]
    refine (hF.moment_le _ (A.input_cont D ξ).measurable 16).trans ?_
    exact pow_le_pow_left₀ zero_le_one
      (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
        (by norm_num) h.one) h.initial) 16
  exact Window.Prediction.single hβ h ha A D ξ (cube_support hr hi hv) hD hA
    (fun z => (he z).trans (precision_room h hm ht hE hs)) i


end

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge
