module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Insertion.Cut
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Count.Balance
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Geometry.Radius
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Support and size of the exact lattice flux weights. The commutator
has no central part. The same estimate applies to any prescribed
velocity bounded on the slightly enlarged annulus. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Insertion

open Critical Real Stress.Fixed
open Construction.Displacement (step step_mem)
open QFTInfra.Foundation (Point radius)
open Current.Lattice.Sector (box_real)
open Rigid.Special.WallFilter.Lattice (diff_support)
open Selection.Speed (spacing)
open scoped ContDiff

def Edge (K : ℝ) : Prop :=
  ∀ u > (0:ℝ), ∀ x y : Point 2, |cut u x - cut u y| ≤ K/u * ‖x-y‖

theorem cut_scale {u : ℝ} (hu : 0 < u) (x : Point 2) : cut u x = cut 1 (u⁻¹ • x) := by
  rw [cut,cut,Stress.Geometry.radius_smul (inv_nonneg.mpr hu.le)]
  apply congrArg smoothTransition
  congr 1
  rw [mul_pow,inv_pow,one_pow,mul_one]
  ring

theorem edge : ∃ K > (0:ℝ), Edge K := by
  have hs := cut_smooth 1
  obtain ⟨K,hK⟩ := ((cut_compact one_pos).fderiv ℝ).exists_bound_of_continuous
    (hs.continuous_fderiv (by simp))
  refine ⟨max 1 K,zero_lt_one.trans_le (le_max_left ..),fun u hu x y => ?_⟩
  have he := (convex_univ (𝕜 := ℝ)).norm_image_sub_le_of_norm_fderiv_le
    (fun p _ => hs.differentiable (by simp) p)
    (fun p _ => (hK p).trans (le_max_right 1 K))
    (Set.mem_univ (u⁻¹ • y)) (Set.mem_univ (u⁻¹ • x))
  rw [cut_scale hu,cut_scale hu y,← Real.norm_eq_abs]
  rw [← smul_sub,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hu.le),← mul_assoc,
    ← div_eq_mul_inv] at he
  exact he

namespace Frame

variable (F : Frame) {u K B : ℝ} {z : Site}

theorem clip_step (h : Edge K) (hK : 0 < K) (hu : 0 < u) (z e : Site) (he : ‖e‖ ≤ 1) :
    |F.clip u (z+e) - F.clip u z| ≤ K/u * (1/exp F.t) * ((exp F.t)^3)⁻¹ := by
  rw [clip,clip,← sub_mul,abs_mul,abs_of_pos (by positivity : 0 < ((exp F.t)^3)⁻¹)]
  have hv := h u hu (F.position (z+e)) (F.position z)
  rw [position_add] at hv ⊢
  rw [add_sub_cancel_left,position_norm] at hv
  exact mul_le_mul_of_nonneg_right (hv.trans (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right he (exp_pos _).le) (div_pos hK hu).le)) (by positivity)

theorem clip_flat (hu : 0 < u) (hR : 128 ≤ u*exp F.t)
    (hz : z ∉ Count.annulus (Count.inner (exp F.t) u)) (e : Site) (he : ‖e‖ ≤ 1) :
    F.clip u (z+e) = F.clip u z := by
  let r := Count.inner (exp F.t) u
  obtain ⟨_,hl,hh⟩ := Count.inner_bounds hR
  have hc := F.clip_cut hu
  rcases le_or_gt ‖z‖ (20*(r:ℝ)) with h | h
  · rw [hc.core z (by linarith only [hR,h,hl]),
      hc.core (z+e) (by linarith only [hR,h,hl,norm_add_le z e,he])]
  have hx : (2048:ℝ)*r < ‖z‖ := by
    have hu : z ∉ box (2048*r) := fun hm => hz (Count.mem_annulus.mpr ⟨hm,h⟩)
    rw [box_real,not_le] at hu
    push_cast at hu
    exact hu
  have hn := norm_sub_le (z+e) e
  rw [add_sub_cancel_right] at hn
  rw [hc.exterior z (by linarith only [hx,hh,hR]),
    hc.exterior (z+e) (by linarith only [hx,hh,hR,he,hn])]

theorem surface_support (hu : 0 < u) (hR : 128 ≤ u*exp F.t)
    (i : Fin 3) (v : Site → ℝ) (hz : z ∉ Count.annulus (Count.inner (exp F.t) u)) :
    Count.commutator (spacing F.t) i (F.clip u) v z = 0 := by
  have hi : ‖step i‖ ≤ 1 := by simpa using box_real.mp (step_mem i)
  rw [Count.commutator_eq,sub_eq_add_neg z,F.clip_flat hu hR hz _ hi,
    F.clip_flat hu hR hz (-step i) (by simpa only [norm_neg] using hi)]
  simp only [sub_self,zero_mul,mul_zero]

theorem surface_pair (hu : 0 < u) (hR : 128 ≤ u*exp F.t)
    (i : Fin 3) (v : Site → ℝ) (X : Observable) :
    Rigid.Special.WallFilter.Lattice.pair (F.extent u+1) (Count.commutator (spacing F.t) i (F.clip u) v) X =
      Count.layer (Count.inner (exp F.t) u) (Count.commutator (spacing F.t) i (F.clip u) v) X := by
  let r := Count.inner (exp F.t) u
  let n := max (F.extent u+1) (2048*r)
  have hf := (F.clip_cut hu).support
  have h₁ (z : Site) (hz : z ∉ box (F.extent u+1)) :
      Count.commutator (spacing F.t) i (F.clip u) v z = 0 := by
    have ha : z ∉ box (F.extent u) := fun h => hz (Cut.box_subset (Nat.le_succ _) h)
    have hw (x : Site) (hx : x ∉ box (F.extent u)) : F.clip u x * v x = 0 := by rw [hf x hx,zero_mul]
    rw [Count.commutator,diff_support (w := fun x => F.clip u x * v x) _ _ hw le_rfl z hz,
      hf z ha,zero_mul,sub_self]
  have hs : Count.annulus r ⊆ box n := Finset.sdiff_subset.trans (Cut.box_subset (le_max_right ..))
  rw [Count.extend_pair h₁ (show F.extent u+1 ≤ n from le_max_left ..)]
  symm
  refine Finset.sum_subset hs fun z _ hz => ?_
  rw [F.surface_support hu hR i v hz,zero_smul]

theorem surface_bound (h : Edge K) (hK : 0 < K) (hu : 0 < u) (hR : 128 ≤ u*exp F.t)
    (i : Fin 3) {v : Site → ℝ}
    (hv : ∀ z : Site, ‖z‖ ≤ 33*(u*exp F.t) → |v z| ≤ B*u)
    (hz : z ∈ Count.annulus (Count.inner (exp F.t) u)) :
    |Count.commutator (spacing F.t) i (F.clip u) v z| ≤ K*B * ((exp F.t)^3)⁻¹ := by
  have hi : ‖step i‖ ≤ 1 := by simpa using box_real.mp (step_mem i)
  have hw (e : Site) (he : ‖e‖ ≤ 1) :
      |(F.clip u (z+e)-F.clip u z) * v (z+e)| ≤
        K/u * (1/exp F.t) * ((exp F.t)^3)⁻¹ * (B*u) := by
    rw [abs_mul]
    exact mul_le_mul (F.clip_step h hK hu z e he)
      (hv _ (by linarith only [Count.inner_outer hR hz,norm_add_le z e,he,hR]))
      (abs_nonneg _) (by positivity)
  have ha : (spacing F.t).val⁻¹ = exp F.t := by simp [spacing,exp_neg]
  rw [Count.commutator_eq,abs_mul,ha,abs_of_pos (half_pos (exp_pos _)),sub_eq_add_neg z]
  refine (mul_le_mul_of_nonneg_left ((abs_sub ..).trans
    (add_le_add (hw _ hi) (hw (-step i) (by simpa only [norm_neg] using hi))))
    (half_pos (exp_pos _)).le).trans_eq ?_
  rw [← two_mul]
  have hp := exp_pos F.t
  field_simp

end Frame

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Insertion
