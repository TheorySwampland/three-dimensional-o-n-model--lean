module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Triple.Definition

/-! The local sites and their auxiliary tips fit in one box. A remote
leg can therefore replace the axial leg in the one-leg layout. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Triple

open NonGaussian Scaling.Collision Split
open Fusion.Estimate.Triple (Layout)
open NearLeg.Label (localSites far_ne)
open Dipole.Label (Far)

variable {i j M s : ℕ} {x u v y z w : Site}

private theorem gap (hj : i + 8 ≤ j) : 4 * 2^i ≤ 2^j := by
  rw [show 4 * 2^i = 2^(i+2) by rw [pow_add,mul_comm]; rfl]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem band (hj : i + 8 ≤ j) (hx : Remote j x) (hu : u ∈ box (4*2^i)) :
    Band j x u := by
  have h : ‖u‖ ≤ (2:ℝ)^j := by
    simpa using (Critical.mem_box_norm.mp hu).trans (Nat.cast_le.mpr (gap hj))
  constructor
  · exact le_trans (by linarith only [hx.1,h]) (norm_sub_norm_le x u)
  · exact (norm_sub_le x u).trans (by linarith only [hx.2,h,norm_nonneg u])

theorem place (hj : i + 8 ≤ j) (hx : Remote j x) (hs : s ≤ 2^i)
    (h : Layout j M s u v y z w) (hb : ∀ q ∈ [u,v,y,z,w], q ∈ box (5*2^i/2)) :
    Placed i j M s x u v y z w := by
  have inside : ∀ q ∈ localSites {y,z,w,v} u s, q ∈ box (4*2^i) := by
    rintro q (rfl | ⟨a,ha,hq⟩)
    · exact Critical.mem_box_norm.mpr ((Critical.mem_box_norm.mp (hb _ List.mem_cons_self)).trans
        (Nat.cast_le.mpr (by omega)))
    have ha' : a ∈ [u,v,y,z,w] := by simp at ha ⊢; tauto
    have ht := dist_triangle q a 0
    rw [dist_zero_right,dist_zero_right] at ht
    apply Critical.mem_box_norm.mpr
    refine ht.trans ((add_le_add hq.dist_le (Critical.mem_box_norm.mp (hb a ha'))).trans ?_)
    rw [← Nat.cast_add]
    exact Nat.cast_le.mpr (by omega)
  have far (q : Site) (hq : q ∈ localSites {y,z,w,v} u s) : Far (2*s) x q := by
    rw [Far,dist_eq_norm]
    refine le_trans ?_ (band hj hx (inside q hq)).1
    exact_mod_cast (show 2*s ≤ 2^j from le_trans (by omega) (gap hj))
  refine ⟨h, ⟨h.location.pos, h.location.small, ?_, h.location.spread, h.location.left,
    fun q hq => far q (.inr ⟨q,hq,.inl rfl⟩)⟩, inside⟩
  exact (far_ne (Nat.mul_pos (by decide) h.location.pos) (far u (.inl rfl))).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Triple
