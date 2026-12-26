module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Fusion.Estimate.Triple.Geometry

/-! Place the tip of each local dipole on a common dyadic scale. All
ordinary and double labels are separated at the chosen fraction of
the sampling distance, including the ordinary point used as a center. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Fusion.Estimate.Triple

open NonGaussian
open Dipole.Label (Far)
open NearLeg.Label (Location zone localSites far_ne)
open NearLeg.Mirror (tip)

variable {i j l k s M L : ℕ} {δ : ℝ} {u v y z w : Site} {Y : Finset Site}

structure Layout (j M s : ℕ) (u v y z w : Site) : Prop where
  nodup : [u,v,y,z,w].Nodup
  avoid : ∀ a ∈ [y,w], ¬zone s a u
  location : Location {y,z,w,v} u (far (2^j)) (M*s) s
  remote : ∀ q ∈ localSites {y,z,w,v} u s, Remote j q
  spread : Far (M*s) w y

theorem cutoff (M : ℕ) (hδ : 0 < δ) :
    ∃ L : ℕ, 0 < L ∧ M + 2 ≤ L ∧ (M:ℝ) + 2 ≤ δ * L := by
  obtain ⟨N,hN⟩ := exists_nat_gt (((M:ℝ) + 2) / δ)
  refine ⟨max N (M+2), by omega, le_max_right _ _, ?_⟩
  exact (div_le_iff₀' hδ).mp (hN.le.trans (Nat.cast_le.mpr (le_max_left _ _)))

private theorem spread (hL : M+2 ≤ L) (hδL : (M:ℝ)+2 ≤ δ*L) (hδ : 0 < δ)
    (hl : L*s ≤ l) (hlr : l ≤ 2^i) (h : Apart (2^i) δ u v Y)
    (hy : y ∈ Y) (hz : z ∈ Y) (hw : w ∈ Y)
    (hyz : (l:ℝ) ≤ dist y z) (hyw : (l:ℝ) ≤ dist y w) (hzw : (l:ℝ) ≤ dist z w) :
    [u,v,y,z,w].Pairwise (Far (M*s+2*s)) := by
  have hh : M*s + 2*s ≤ l := by rw [← Nat.add_mul]; exact (Nat.mul_le_mul_right s hL).trans hl
  have hδ' : ((M*s+2*s:ℕ):ℝ) ≤ δ * (↑(2^i:ℕ):ℝ) := by
    rw [← Nat.add_mul, Nat.cast_mul, Nat.cast_add, Nat.cast_two]
    refine (mul_le_mul_of_nonneg_right hδL (Nat.cast_nonneg s)).trans ?_
    rw [mul_assoc, ← Nat.cast_mul]
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (hl.trans hlr)) hδ.le
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq]
  unfold Far
  exact ⟨⟨hδ'.trans h.gap, hδ'.trans (h.gapLeft _ hy), hδ'.trans (h.gapLeft _ hz),
      hδ'.trans (h.gapLeft _ hw)⟩,
    ⟨hδ'.trans (h.gapRight _ hy), hδ'.trans (h.gapRight _ hz), hδ'.trans (h.gapRight _ hw)⟩,
    ⟨(Nat.cast_le.mpr hh).trans hyz, (Nat.cast_le.mpr hh).trans hyw⟩,
    (Nat.cast_le.mpr hh).trans hzw, fun _ he => he.elim, .nil⟩

theorem layout (hij : i+2 ≤ j) (hM : 0 < M) (hL : M+2 ≤ L)
    (hδL : (M:ℝ)+2 ≤ δ*L) (hδ : 0 < δ) (hs : 0 < s) (hl : L*s ≤ l) (hlr : l ≤ 2^i)
    (h : Apart (2^i) δ u v Y) (hy : y ∈ Y) (hz : z ∈ Y) (hw : w ∈ Y)
    (hyz : (l:ℝ) ≤ dist y z) (hyw : (l:ℝ) ≤ dist y w) (hzw : (l:ℝ) ≤ dist z w) :
    Layout j M s u v y z w := by
  have hsp := spread hL hδL hδ hl hlr h hy hz hw hyz hyw hzw
  have hb := in_box h hy hz hw
  have hsi := (Nat.le_mul_of_pos_left s (by omega : 0 < L)).trans (hl.trans hlr)
  have hright := remote_local hij hsi hb
  have hfar (q : Site) (hq : q ∈ ({y,z,w,v} : Set Site)) : Far (2*s) u q := by
    have hq' : q ∈ [v,y,z,w] := by simp at hq ⊢; tauto
    exact ((List.pairwise_cons.mp hsp).1 _ hq').mono (Nat.le_add_left _ _)
  have hn : 0 < M*s + 2*s := by positivity
  refine ⟨hsp.imp (fun hh => far_ne hn hh), ?_, ?_, hright, (Far.symm
    (show Far l y w from hyw)).mono (by
      exact (Nat.mul_le_mul_right s (by omega : M ≤ L)).trans hl)⟩
  · intro a ha hu
    have ha' : a ∈ ({y,z,w,v} : Set Site) := by simp at ha ⊢; tauto
    exact far_ne hs (hu.boundary (hfar _ ha')) rfl
  refine ⟨hs, Nat.le_mul_of_pos_left _ hM, ?_, ?_, fun x hx _ hz _ => hz.boundary
    (hfar x hx), ?_⟩
  · have hu := (remote hij (hb u List.mem_cons_self)).1
    intro he
    rw [he, dist_self] at hu
    exact (by positivity : 0 < 2 * (2:ℝ)^j).not_ge hu
  · intro a ha b hb' hne
    have : Std.Symm (Far (M*s+2*s)) := ⟨fun _ _ => Far.symm⟩
    have hsub : ∀ a ∈ ({y,z,w,v} : Set Site), a ∈ [u,v,y,z,w] :=
      fun a ha => by simp at ha ⊢; tauto
    exact hsp.set_pairwise (hsub _ ha) (hsub _ hb') hne
  · intro a ha
    have hr := (hright a (.inr ⟨a,ha,.inl rfl⟩)).1
    refine le_trans ?_ hr
    rw [Nat.cast_mul, Nat.cast_two]
    refine mul_le_mul_of_nonneg_left ?_ zero_le_two
    exact_mod_cast hsi.trans (Nat.pow_le_pow_right (by decide) (by omega : i ≤ j))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Fusion.Estimate.Triple
end
