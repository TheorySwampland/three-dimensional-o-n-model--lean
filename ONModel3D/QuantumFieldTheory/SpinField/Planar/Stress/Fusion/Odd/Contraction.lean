module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fusion.Odd.Geometry
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fusion.Fold.Transfer

/-!
# Contracting a finite separated packet

All lattice sites of the packet enter an arbitrarily small box.
Their unlike-pair separation is a fixed positive multiple of the
contraction scale. The exterior lists stay separated throughout.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fusion.Odd

open Critical Critical.Interaction Scaling.Collision Filter QFTInfra.Foundation
open Scaling.Collision.Odd (blend Target singleAt normalAt)
open Scaling.Collision.Ring (Stack Gauge factor homogeneous)
open Scaling.Collision.Replica (tags)
open Scaling.Collision.Replica.Probe (assign)
open NonGaussian.Harmonic.Spatial (index point)
open Fusion.Charge (reading Channel representative_limit)
open Fold (Words aggregate value anchor one)
open scoped Topology

variable {ν : State} {z : UnitFn} {K : Kernel 2} {Δ c : ℝ}
    {A B P N P' N' : List (Point 2)} {b H D : ℝ} {d : ℕ}

def shrink (s : ℝ) (A : List (Point 2)) : List (Point 2) := A.map (s • ·)

def sites (k : ℕ) (s : ℝ) (A : List (Point 2)) : List Site :=
  (shrink s A).map (index k)

theorem sites_length (k : ℕ) (s : ℝ) (A : List (Point 2)) :
    (sites k s A).length = A.length := by simp [sites,shrink]

theorem distinct (ha : (A ++ B).Nodup) (hs : (0 :: (P ++ N)).Nodup) :
    ∀ᶠ s : ℝ in 𝓝[>] 0, ((shrink s A ++ P) ++ (shrink s B ++ N)).Nodup := by
  obtain ⟨hz,ht⟩ := List.nodup_cons.mp hs
  have hout : {y : Point 2 | y ∉ P ++ N} ∈ 𝓝 (0 : Point 2) :=
    (P ++ N).finite_toSet.isClosed.isOpen_compl.mem_nhds hz
  have he : ∀ᶠ s : ℝ in 𝓝[>] 0, ∀ y ∈ A ++ B, s • y ∉ P ++ N :=
    (eventually_all_finite (A ++ B).finite_toSet).mpr
      fun y _ => (Fold.scale_zero y).eventually hout
  filter_upwards [self_mem_nhdsWithin,he] with s hs' hh
  have hp : 0 < s := hs'
  have h₀ : (shrink s (A ++ B) ++ (P ++ N)).Nodup := by
    refine (ha.map (smul_right_injective _ hp.ne')).append ht ?_
    intro y hy
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hy
    exact hh x hx
  have hp' : (shrink s B ++ P).Perm (P ++ shrink s B) := List.perm_append_comm
  have h := (hp'.append_right N).append_left (shrink s A)
  simp only [List.append_assoc] at h ⊢
  apply h.nodup_iff.mp
  simpa only [shrink,List.map_append,List.append_assoc] using h₀

theorem separation (ha : (A ++ B).Nodup) :
    ∃ D : ℝ, 0 < D ∧ ∀ x ∈ A, ∀ y ∈ B, D < dist x y := by
  have hh : ∀ᶠ D in 𝓝 (0 : ℝ), ∀ x ∈ A, ∀ y ∈ B, D < dist x y :=
    (eventually_all_finite A.finite_toSet).mpr fun x hx =>
      (eventually_all_finite B.finite_toSet).mpr fun y hy =>
        gt_mem_nhds (dist_pos.mpr (by rintro rfl; exact ha.disjoint hx hy))
  exact ((show ∀ᶠ D : ℝ in 𝓝[>] 0, 0 < D from self_mem_nhdsWithin).and
    (hh.filter_mono nhdsWithin_le_nhds)).exists

private theorem inside_list (hb : 0 < b) (A : List (Point 2)) :
    ∀ᶠ s : ℝ in 𝓝[>] 0, ∀ᶠ k in atTop, ∀ x ∈ sites k s A,
      Scaling.Collision.Odd.Inside k b x := by
  have hh : ∀ᶠ s : ℝ in 𝓝[>] 0, ∀ x ∈ A, ∀ᶠ k in atTop,
      Scaling.Collision.Odd.Inside k b (index k (s • x)) :=
    (eventually_all_finite A.finite_toSet).mpr fun x _ => Fold.eventually_inside hb x
  filter_upwards [hh] with s hs
  filter_upwards [(eventually_all_finite A.finite_toSet).mpr hs] with k hk x hx
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hy
  exact hk z hz

theorem eventual_close (hb : 0 < b) (hd : 0 < D)
    (ha : ∀ x ∈ A, ∀ y ∈ B, D < dist x y) :
    ∀ᶠ s : ℝ in 𝓝[>] 0, 0 < s * D ∧ s * D ≤ b ∧
      ∀ᶠ k in atTop, Close k b (s * D) (sites k s A) (sites k s B) := by
  have hid : Tendsto (fun s : ℝ => s) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hs := hid.mul_const D
  rw [zero_mul] at hs
  filter_upwards [self_mem_nhdsWithin, hs.eventually_le_const hb,
    inside_list hb A, inside_list hb B] with s h₀ h₁ h₂ h₃
  have hp : 0 < s := h₀
  have hpd := mul_pos hp hd
  have he : ∀ᶠ k in atTop, ∀ x ∈ A, ∀ y ∈ B,
      s * D / 4 ≤ dist (point k (index k (s • x))) (point k (index k (s • y))) := by
    refine (eventually_all_finite A.finite_toSet).mpr fun x hx =>
      (eventually_all_finite B.finite_toSet).mpr fun y hy =>
        ((representative_limit _).dist (representative_limit _)).eventually_const_le ?_
    rw [dist_eq_norm, ← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos hp,← dist_eq_norm]
    exact lt_trans (by linarith only [hpd] : s * D / 4 < s * D)
      (mul_lt_mul_of_pos_left (ha x hx y hy) hp)
  refine ⟨hpd,h₁,?_⟩
  filter_upwards [h₂,h₃,he] with k hk hk' he
  refine ⟨hpd,h₁,hk,hk',?_⟩
  intro i hi j hj
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hi
  obtain ⟨x',hx',rfl⟩ := List.mem_map.mp hx
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hj
  obtain ⟨y',hy',rfl⟩ := List.mem_map.mp hy
  exact he x' hx' y' hy'

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fusion.Odd
end
