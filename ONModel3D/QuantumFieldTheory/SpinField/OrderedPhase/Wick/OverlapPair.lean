module

public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Wick.Enlarge
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Wick.LocalZero

/-! Remove the overlap of two fixed slots. The separated term vanishes
by hypothesis. Each remaining term costs five powers of the mesh, while
the number of tiles costs only three inverse powers. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Wick

open Filter QFTInfra.Foundation
open scoped Topology
open Critical (RealTest)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticePoint)

variable {n : ℕ}

/-- A local bound for a pair of slots, with all other tests fixed. -/
def PairBound (F : (Fin n → RealTest) →ₘₗ[ℝ] ℝ) (f : Fin n → RealTest) (i j : Fin n) : Prop :=
  ∃ D : ℝ, 0 < D ∧ ∀ (x : Point 2) (r : ℝ), 0 < r → r ≤ 1 → ∀ u v : RealTest,
    (∀ y, ‖u y‖ ≤ ‖f i y‖) → (∀ y, ‖v y‖ ≤ ‖f j y‖) →
    (∀ y, r < ‖y-x‖ → u y = 0) → (∀ y, r < ‖y-x‖ → v y = 0) →
    |F (Function.update (Function.update f i u) j v)| ≤ D * r^5

private theorem norm_localize_le {χ : RealTest} (hχ : ∀ x, χ x ∈ Set.Icc (0 : ℝ) 1)
    (g : RealTest) (x : Point 2) : ‖testMul χ g x‖ ≤ ‖g x‖ := by
  rw [testMul_apply,norm_mul,Real.norm_of_nonneg (hχ x).1]
  exact mul_le_of_le_one_left (norm_nonneg _) (hχ x).2

theorem eq_zero_of_pairBound {F : (Fin n → RealTest) →ₘₗ[ℝ] ℝ} {f : Fin n → RealTest}
    {i j : Fin n} (hij : i ≠ j) (hfi : HasCompactSupport (⇑(f i))) (hb : PairBound F f i j)
    (hsep : ∀ u v : RealTest, tsupport (⇑u) ⊆ tsupport (⇑(f i)) →
      tsupport (⇑v) ⊆ tsupport (⇑(f j)) → Disjoint (tsupport (⇑u)) (tsupport (⇑v)) →
      F (Function.update (Function.update f i u) j v) = 0) :
    F f = 0 := by
  obtain ⟨D,hD,H⟩ := hb
  obtain ⟨ψ,_,hψ,hout,hs⟩ := exists_partition_bump
  obtain ⟨C,hC,hwindow⟩ := exists_tile_window ψ hout hs hfi.isCompact
  have ht : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hlim := (ht.pow 2).const_mul (C * (D * 4^5))
  rw [zero_pow (by decide : 2 ≠ 0),mul_zero] at hlim
  apply abs_nonpos_iff.mp
  apply ge_of_tendsto hlim
  have hpos : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε := self_mem_nhdsWithin
  filter_upwards [hpos,ht.eventually (gt_mem_nhds (show (0 : ℝ) < 1/4 by norm_num))]
    with ε hε hsmall
  obtain ⟨S,hS,hsum⟩ := hwindow ε hε (by linarith)
  let u (k : Site) := testMul (tile ψ ε hε k) (f i)
  let v (k : Site) := testMul (enlarge ε hε k) (f j)
  have hsum' : F f = ∑ k ∈ S, F (Function.update f i (u k)) := by
    rw [← F.map_update_sum S i u f,show ∑ k ∈ S, u k = f i from sum_testMul_tile (f i) hsum,
      Function.update_eq_self]
  have hnear (k : Site) : |F (Function.update f i (u k))| ≤ D * (4*ε)^5 := by
    have hfar := hsep (u k) (f j - v k) (tsupport_testMul_right _ _)
      (tsupport_sub_testMul _ _) ((disjoint_tile_sub_enlarge hout hε k (f j)).mono_left
        (tsupport_testMul_left _ _))
    have hloc : F (Function.update (Function.update f i (u k)) j (v k)) =
        F (Function.update f i (u k)) := by
      rw [F.map_update,Function.update_of_ne hij.symm,hfar,sub_zero]
    rw [← hloc]
    apply H (latticePoint ε k) (4*ε) (by positivity) (by linarith)
    · exact norm_localize_le (fun x => by rw [tile_apply]; exact hψ _) (f i)
    · exact norm_localize_le (enlarge_mem ε hε k) (f j)
    · intro y hy
      by_contra hn
      have hd := Metric.mem_closedBall.mp (tsupport_tile_subset hout hε k
        (tsupport_testMul_left _ _ (subset_tsupport (⇑(u k)) hn)))
      rw [dist_eq_norm] at hd
      linarith
    · intro y hy
      rw [show v k = testMul (enlarge ε hε k) (f j) from rfl,
        testMul_apply,enlarge_zero hε k y hy,zero_mul]
  rw [hsum']
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum (fun k _ => hnear k)).trans ?_)
  rw [Finset.sum_const,nsmul_eq_mul]
  calc
    _ = ((S.card : ℝ) * ε^3) * (D * 4^5) * ε^2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hS (by positivity))
      (sq_nonneg _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Wick
end
