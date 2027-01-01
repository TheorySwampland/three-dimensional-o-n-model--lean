module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Shield.Product
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Locate the center of an annulus on the physical lattice. The one-unit error includes the rounding of a continuous sensor location. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment.Shelter

open Filter MeasureTheory Real Critical NonGaussian Stress.Fixed
open Equator.Quiet.Profile
open Equator.Quiet.Profile.Insertion (Frame CompactSource)
open Equator.Quiet.Profile.Price (Paid)
open QFTInfra.Foundation (Point)
open Source.Cloud (leg)
open Source.Insertion (cov)
open scoped Classical
open StatisticalMechanics
open Equator.Quiet.Profile.Price (Charged mean weight)


variable {Ω D I J : Finset Site} {a v : Site → ℝ} {X Y : Observable} {M N ε : ℝ}
    {R d : ℕ} {t : Site}
variable {F : Frame} {f g : Point 2 → ℝ}
variable {z : Site} {x : Point 2} {ω : Point 2 → ℝ} {u w b l U K : ℝ} {n : ℕ}
variable {A r W : ℝ} {p : Point 2}

theorem nearest (F : Frame) (ht : 0 ≤ F.t) (p : Point 2) :
    ∃ t : Site, dist (F.position t) p ≤ 1 := by
  refine ⟨fun j => ⌊p j * exp F.t⌋,?_⟩
  rw [dist_eq_norm]
  refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i => ?_
  rw [Real.norm_eq_abs,Pi.sub_apply,abs_le]
  change -1 ≤ (⌊p i * exp F.t⌋:ℝ) / exp F.t - p i ∧
    (⌊p i * exp F.t⌋:ℝ) / exp F.t - p i ≤ 1
  have hh := div_le_div_of_nonneg_right (Int.floor_le (p i * exp F.t)) (exp_pos F.t).le
  rw [mul_div_cancel_right₀ _ (exp_pos F.t).ne'] at hh
  refine ⟨le_sub_iff_add_le.mpr ((le_div_iff₀ (exp_pos _)).mpr ?_),by linarith only [hh]⟩
  linarith only [Int.lt_floor_add_one (p i * exp F.t),one_le_exp ht]

theorem near_move (h : dist (F.position t) p ≤ 1)
    (hr : A * exp F.t ≤ R) (hi : ∀ i ∈ I, dist (F.position i) p + 1 ≤ A) :
    move (-t) I ⊆ box R := by
  intro i hm
  rw [move_mem,neg_neg] at hm
  have h₁ := dist_triangle_right (F.position (t+i)) (F.position t) p
  have h₂ : dist (F.position (t+i)) (F.position t) ≤ A := by
    linarith only [h₁,h,hi _ hm]
  exact (mem_move t i).mp ((F.moved_iff ..).mpr
    ((mul_le_mul_of_nonneg_right h₂ (exp_pos _).le).trans hr))

theorem far_move (h : dist (F.position t) p ≤ 1)
    (hd : (d:ℝ) ≤ A * exp F.t) (hi : ∀ i ∈ I, A+1 < dist (F.position i) p) :
    Disjoint (move (-t) I) (box d) := by
  refine Finset.disjoint_left.mpr fun i hm hb => ?_
  rw [move_mem,neg_neg] at hm
  have h₁ := dist_triangle (F.position (t+i)) (F.position t) p
  have h₂ := (le_of_mul_le_mul_right
    (((F.moved_iff ..).mp ((mem_move t i).mpr hb)).trans hd) (exp_pos _))
  linarith only [h₁,h₂,h,hi _ hm]

theorem close_region (hl : 0 < l) (ht : 1 ≤ l*exp F.t) (hu : 10^7*l ≤ 1)
    {i : Site} (hi : i ∈ F.region z l) : dist (F.position i) (F.position z) ≤ 1 := by
  have hh := (F.moved_iff ..).mp hi
  refine le_of_mul_le_mul_right ?_ (exp_pos F.t)
  linarith only [hh,ht,mul_le_mul_of_nonneg_right hu (exp_pos F.t).le,
    Nat.ceil_lt_add_one (by positivity : 0 ≤ 8*l*exp F.t)]

theorem close_envelope (hl : 0 < l) (ht : 1 ≤ l*exp F.t) (hu : 10^7*l ≤ 1)
    {i : Site} (hi : i ∈ envelope F z l) :
    dist (F.position i) 0 ≤ 1 ∨ dist (F.position i) (F.position z) ≤ 1 := by
  rcases Finset.mem_union.mp hi with h|h
  · left
    rw [dist_zero_right,Frame.position_norm,div_le_iff₀ (exp_pos F.t)]
    rw [mem_box_norm,Nat.cast_mul,Nat.cast_ofNat] at h
    linarith only [h,ht,mul_le_mul_of_nonneg_right hu (exp_pos F.t).le,
      Nat.ceil_lt_add_one (by positivity : 0 ≤ 8*l*exp F.t)]
  exact Or.inr (close_region hl ht hu h)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment.Shelter
end
