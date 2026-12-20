module

public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Wick.TileDerivativeBasic

/-! A scaled cutoff costs two inverse powers of the mesh after the
Laplacian. Subtraction at the tile center saves one power in both
the ordinary and the differentiated slots. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Wick

open QFTInfra.Foundation
open Critical (RealTest)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticePoint)

private theorem product_bound {u g : RealTest} {x : Point 2} {ε δ M A : ℝ}
    (hε : 0 < ε) (hε' : ε ≤ 1) (hd : ε ≤ δ) (hM : 0 < M) (hA : 0 < A)
    (hu : ∀ i, ‖u x‖ ≤ M ∧ ‖axisDerivative i u x‖ ≤ M / ε ∧
      ‖axisDerivative i (axisDerivative i u) x‖ ≤ M / ε^2)
    (hg : ∀ i, ‖axisDerivative i g x‖ ≤ A ∧ ‖axisDerivative i (axisDerivative i g) x‖ ≤ A)
    (hv : x ∈ tsupport (⇑u) → ‖g x‖ ≤ A * δ) :
    ‖negativeLaplace (testMul u g) x‖ ≤ 12 * M * A * δ / ε^2 ∧
      ‖testMul u g x‖ ≤ M * A * δ := by
  have hd' := hε.trans_le hd
  have hm (w : RealTest) (hw : tsupport (⇑w) ⊆ tsupport (⇑u)) {K : ℝ} (hk : ‖w x‖ ≤ K) :
      ‖w x * g x‖ ≤ K * (A * δ) := by
    have hk' := (norm_nonneg _).trans hk
    by_cases hx : w x = 0
    · rw [hx, zero_mul, norm_zero]
      positivity
    rw [norm_mul]
    exact mul_le_mul hk (hv (hw (subset_tsupport (⇑w) hx))) (norm_nonneg _) hk'
  refine ⟨?_, ?_⟩
  · let T := M * A * δ / ε^2
    have ht : M / ε * A ≤ T := by
      rw [div_mul_eq_mul_div, show T = M * A * δ / ε^2 by rfl, div_le_div_iff₀ hε (by positivity)]
      calc
        _ = M * A * ε * ε := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hd (by positivity)) hε.le
    have ht' : M * A ≤ T := (mul_le_mul_of_nonneg_right
      ((le_div_iff₀ hε).mpr (mul_le_of_le_one_right hM.le hε')) hA.le).trans ht
    have he (i : Fin 3) :
        ‖axisDerivative i (axisDerivative i (testMul u g)) x‖ ≤ 4 * T := by
      obtain ⟨h₀,h₁,h₂⟩ := hu i
      obtain ⟨hg₁,hg₂⟩ := hg i
      have hs : tsupport (⇑(axisDerivative i (axisDerivative i u))) ⊆ tsupport (⇑u) :=
        (SchwartzMap.tsupport_lineDerivOp_subset (Pi.single i 1 : Point 2)
          (axisDerivative i u)).trans (SchwartzMap.tsupport_lineDerivOp_subset _ u)
      have htop : ‖axisDerivative i (axisDerivative i u) x * g x‖ ≤ T :=
        (hm _ hs h₂).trans_eq (by unfold T; ring)
      have hmid : ‖axisDerivative i u x * axisDerivative i g x‖ ≤ T := by
        rw [norm_mul]
        exact (mul_le_mul h₁ hg₁ (norm_nonneg _) (by positivity)).trans ht
      have hbot : ‖u x * axisDerivative i (axisDerivative i g) x‖ ≤ T := by
        rw [norm_mul]
        exact (mul_le_mul h₀ hg₂ (norm_nonneg _) hM.le).trans ht'
      simp only [axisDerivative_testMul, map_add, add_apply, testMul_apply]
      rw [show 4 * T = (T + T) + (T + T) by ring]
      exact (norm_add_le _ _).trans (add_le_add
        ((norm_add_le _ _).trans (add_le_add htop hmid))
        ((norm_add_le _ _).trans (add_le_add hmid hbot)))
    rw [negativeLaplace, neg_apply, sum_apply, norm_neg]
    refine (norm_sum_le_of_le Finset.univ fun i _ => he i).trans_eq ?_
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, T]
    push_cast
    ring
  · rw [testMul_apply, mul_assoc]
    exact hm u (Set.Subset.refl _) (hu 0).1

theorem exists_laplace_tile_bound (ψ f : RealTest) :
    ∃ C : ℝ, 0 < C ∧ ∀ (ε : ℝ) (hε : 0 < ε), ε ≤ 1 → ∀ (k : Site) (x : Point 2),
      ‖negativeLaplace (testMul (tile ψ ε hε k) f) x‖ ≤ C / ε^2 := by
  obtain ⟨M,hM,H⟩ := exists_tile_derivative_bound ψ
  obtain ⟨A,hA,Hf⟩ := exists_test_derivative_bound f
  refine ⟨12 * M * A, by positivity, fun ε hε hε' k x => ?_⟩
  simpa only [mul_one] using (product_bound hε hε' hε' hM hA (fun i => H ε hε k i x)
    (fun i => (Hf i x).2) (fun _ => by simpa only [mul_one] using (Hf 0 x).1)).1

private theorem exists_sub_test_bound (v f : RealTest) :
    ∃ A : ℝ, 0 < A ∧ ∀ y x : Point 2,
      let g := testMul v f - (v y) • f
      (∀ i, ‖axisDerivative i g x‖ ≤ A ∧ ‖axisDerivative i (axisDerivative i g) x‖ ≤ A) ∧
      ∀ ε : ℝ, 0 < ε → ‖x - y‖ ≤ 2 * ε → ‖g x‖ ≤ A * ε := by
  obtain ⟨U,hU,Hu⟩ := exists_test_derivative_bound (testMul v f)
  obtain ⟨V,hV,Hv⟩ := exists_test_derivative_bound v
  obtain ⟨W,hW,Hf⟩ := exists_test_derivative_bound f
  obtain ⟨L,hL,Hl⟩ := exists_test_lipschitz_bound v
  refine ⟨U + V * W + 2 * L * W, by positivity, fun y x => ?_⟩
  have hd {a b : ℝ} (ha : ‖a‖ ≤ U) (hb : ‖b‖ ≤ W) :
      ‖a - v y • b‖ ≤ U + V * W + 2 * L * W := by
    refine (norm_sub_le _ _).trans ((add_le_add ha ?_).trans (le_add_of_nonneg_right (by positivity)))
    rw [norm_smul]
    exact mul_le_mul (Hv 0 y).1 hb (norm_nonneg _) hV.le
  constructor
  · intro i
    simp only [map_sub, map_smul, sub_apply, smul_apply]
    exact ⟨hd (Hu i x).2.1 (Hf i x).2.1, hd (Hu i x).2.2 (Hf i x).2.2⟩
  · intro ε hε hx
    simp only [sub_apply, smul_apply, smul_eq_mul, testMul_apply, ← sub_mul, norm_mul]
    calc
      _ ≤ L * (2 * ε) * W := mul_le_mul
        ((Hl x y).trans (mul_le_mul_of_nonneg_left hx hL.le)) (Hf 0 x).1
        (norm_nonneg _) (by positivity)
      _ = 2 * L * W * ε := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) hε.le

private theorem exists_tile_sub_estimates (ψ v f : RealTest) (hout : ∀ x, 2 < ‖x‖ → ψ x = 0) :
    ∃ C D : ℝ, 0 < C ∧ 0 < D ∧ ∀ (ε : ℝ) (hε : 0 < ε), ε ≤ 1 → ∀ (k : Site) (x : Point 2),
      let g := testMul v f - (v (latticePoint ε k)) • f
      ‖negativeLaplace (testMul (tile ψ ε hε k) g) x‖ ≤ C / ε ∧
        ‖testMul (tile ψ ε hε k) g x‖ ≤ D * ε := by
  obtain ⟨M,hM,H⟩ := exists_tile_derivative_bound ψ
  obtain ⟨A,hA,Ha⟩ := exists_sub_test_bound v f
  refine ⟨12 * M * A, M * A, by positivity, by positivity, fun ε hε hε' k x => ?_⟩
  obtain ⟨hg,hv⟩ := Ha (latticePoint ε k) x
  have h := product_bound hε hε' le_rfl hM hA (fun i => H ε hε k i x) hg (fun hx =>
    hv ε hε (by simpa only [Metric.mem_closedBall, dist_eq_norm] using tsupport_tile_subset hout hε k hx))
  rwa [show 12 * M * A * ε / ε^2 = 12 * M * A / ε by field_simp] at h

theorem exists_laplace_tile_sub_bound (ψ v f : RealTest) (hout : ∀ x, 2 < ‖x‖ → ψ x = 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ (ε : ℝ) (hε : 0 < ε), ε ≤ 1 → ∀ (k : Site) (x : Point 2),
      ‖negativeLaplace (testMul (tile ψ ε hε k)
        (testMul v f - (v (latticePoint ε k)) • f)) x‖ ≤ C / ε := by
  obtain ⟨C,_,hC,_,H⟩ := exists_tile_sub_estimates ψ v f hout
  exact ⟨C,hC,fun ε hε hε' k x => (H ε hε hε' k x).1⟩

theorem exists_tile_sub_bound (ψ v f : RealTest) (hout : ∀ x, 2 < ‖x‖ → ψ x = 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ (ε : ℝ) (hε : 0 < ε), ε ≤ 1 → ∀ (k : Site) (x : Point 2),
      ‖testMul (tile ψ ε hε k) (testMul v f - (v (latticePoint ε k)) • f) x‖ ≤ C * ε := by
  obtain ⟨_,D,_,hD,H⟩ := exists_tile_sub_estimates ψ v f hout
  exact ⟨D,hD,fun ε hε hε' k x => (H ε hε hε' k x).2⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Wick
end
