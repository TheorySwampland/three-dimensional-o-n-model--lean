module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Footprint.Exterior.Weak.Space
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Footprint.Exterior.Weak

open Filter
open scoped RealInnerProductSpace Topology

variable {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (J : E →ₗᵢ[ℝ] H) (U : Ultrafilter ℕ) (Q : ℕ → Submodule ℝ H)

open Submodule

variable {ι : Type*} (P : Submodule ℝ E) (B A : ι → ℕ → Submodule ℝ H)
    [∀ j i, (B j i).HasOrthogonalProjection] [∀ j i, (A j i).HasOrthogonalProjection]

theorem estimate (D T : Submodule ℝ H) [D.HasOrthogonalProjection] [T.HasOrthogonalProjection]
    (v f : H) (hf : f ∈ D) :
    |⟪v,f⟫ - ⟪v,T.starProjection f⟫| ≤ dist (D.starProjection v) (T.starProjection v) * ‖f‖ := by
  have hd := abs_real_inner_le_norm (D.starProjection v - T.starProjection v) f
  rw [inner_sub_left,inner_starProjection_left_eq_right,inner_starProjection_left_eq_right,
    starProjection_eq_self_iff.mpr hf] at hd
  rw [dist_eq_norm]
  exact hd

variable [CompleteSpace E] [CompleteSpace H]

/-- A uniformly small prediction difference on magnetic tests makes
every weak reading a norm limit of weak readings in the smaller records. -/
theorem capture (hp : IsClosed (P : Set E)) (hq : limits J U Q ≤ P)
    (hb : ∀ j, limits J U (B j) ≤ P)
    (ha : ∀ j, ∀ᶠ i in U, Q i ≤ A j i)
    (hd : ∀ x ∈ P, ∀ ε : ℝ, 0 < ε → ∃ j, ∀ᶠ i in U,
      dist ((A j i).starProjection (J x)) ((B j i).starProjection (J x)) ≤ ε) :
    limits J U Q ≤ (⨆ j, limits J U (B j)).topologicalClosure := by
  intro y hy
  let M := (⨆ j, limits J U (B j)).topologicalClosure
  have hM : M ≤ P := topologicalClosure_minimal _ (iSup_le hb) hp
  let z := y - M.starProjection y
  have hz : z ∈ P := P.sub_mem (hq hy) (hM (M.starProjection_apply_mem y))
  obtain ⟨f,C,hC,hf,hf'⟩ := hy
  have he : ⟪z,y⟫ = 0 := by
    by_contra hn
    let ε := |⟪z,y⟫| / (|C| + 1)
    have hc : 0 < |C|+1 := add_pos_of_nonneg_of_pos (abs_nonneg _) zero_lt_one
    have hε : 0 < ε := div_pos (abs_pos.mpr hn) hc
    obtain ⟨j,hj⟩ := hd z hz ε hε
    let g (i : ℕ) := (B j i).starProjection (f i)
    have hg : ∀ᶠ i in U, ‖g i‖ ≤ C :=
      hC.mono fun i hi => ((B j i).norm_starProjection_apply_le _).trans hi
    obtain ⟨b,hb',ht⟩ := extract J U (B j) hg
      (.of_forall fun i => (B j i).starProjection_apply_mem _)
    have hm : b ∈ M :=
      (le_iSup (fun k => limits J U (B k)) j |>.trans
        (⨆ k, limits J U (B k)).le_topologicalClosure) hb'
    have hzero : ⟪z,b⟫ = 0 := starProjection_inner_eq_zero y _ hm
    have hsmall : |⟪z,y⟫ - ⟪z,b⟫| ≤ ε * |C| := by
      apply le_of_tendsto (((hf' z).sub (ht z)).abs)
      filter_upwards [hf,hC,hj,ha j] with i hi hi' hi'' hqi
      exact (estimate (A j i) (B j i) (J z) (f i) (hqi hi)).trans
        (mul_le_mul hi'' (hi'.trans (le_abs_self _)) (norm_nonneg _) hε.le)
    rw [hzero,sub_zero] at hsmall
    have hmul : ε * (|C| + 1) = |⟪z,y⟫| := div_mul_cancel₀ _ hc.ne'
    linarith only [hsmall,hmul,hε]
  have hzz : ⟪z,z⟫ = 0 := by
    change ⟪z,y - M.starProjection y⟫ = 0
    rw [inner_sub_right,he,show ⟪z,M.starProjection y⟫ = 0 from
      starProjection_inner_eq_zero y _ (M.starProjection_apply_mem _),sub_zero]
  exact starProjection_eq_self_iff.mp (sub_eq_zero.mp (inner_self_eq_zero.mp hzz)).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Footprint.Exterior.Weak
end
