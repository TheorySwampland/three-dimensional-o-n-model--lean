module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Recursion.Columns
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.Positivity

/-! Recover a slow past orbit from its finitely many readings at the
last time. The recovery operators are uniformly bounded when all
the readings have factors at least one. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Recursion

open Real

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] {I : Type*} [Fintype I]

private def endpoints (T : H →L[ℝ] H) (γ : ℝ) : Submodule ℝ H where
  carrier := {x | ∃ (y : ℤ → H) (B : ℝ), y 0 = x ∧ (∀ n < 0, y (n+1) = T (y n)) ∧
    ∀ n ≤ 0, ‖y n‖ ≤ B*exp (γ*n.natAbs)}
  zero_mem' := ⟨0,0,rfl,by simp,by simp⟩
  add_mem' := by
    rintro _ _ ⟨y,B,rfl,hy,hB⟩ ⟨z,C,rfl,hz,hC⟩
    refine ⟨fun n => y n+z n,B+C,rfl,fun n hn => ?_,fun n hn => ?_⟩
    · simp only [hy n hn,hz n hn,map_add]
    · rw [add_mul]
      exact (norm_add_le _ _).trans (add_le_add (hB n hn) (hC n hn))
  smul_mem' := by
    rintro c _ ⟨y,B,rfl,hy,hB⟩
    refine ⟨fun n => c • y n,‖c‖*B,rfl,fun n hn => ?_,fun n hn => ?_⟩
    · simp only [hy n hn,map_smul]
    · rw [norm_smul,mul_assoc]
      exact mul_le_mul_of_nonneg_left (hB n hn) (norm_nonneg c)

variable {T : H →L[ℝ] H} {u : I → H →L[ℝ] ℝ} {a : I → ℝ} {t γ : ℝ}

private theorem Columns.recover (h : Columns T u a t) (hγ : t*exp γ < 1) :
    ∃ D : (I → ℝ) →L[ℝ] H, ∀ x ∈ endpoints T γ, D (fun i => u i x) = x := by
  let V := endpoints T γ
  let U : V →ₗ[ℝ] I → ℝ := LinearMap.pi fun i => (u i).toLinearMap.comp V.subtype
  have hk : LinearMap.ker U = ⊥ := by
    refine eq_bot_iff.mpr ?_
    rintro ⟨x,hx⟩ hz
    obtain ⟨y,B,rfl,hy,hB⟩ := hx
    apply (Submodule.mem_bot _).mpr
    exact Subtype.ext (h.past hγ hy hB fun i => congrFun (LinearMap.mem_ker.mp hz) i)
  obtain ⟨D,hD⟩ := LinearMap.exists_leftInverse_of_injective U hk
  refine ⟨(V.subtype.comp D).toContinuousLinearMap,fun x hx => ?_⟩
  exact congrArg V.subtype (DFunLike.congr_fun hD ⟨x,hx⟩)

private theorem shifted_endpoint (hγ : 0 ≤ γ) {y : ℤ → H} {B : ℝ}
    (hy : ∀ n < 0, y (n+1) = T (y n)) (hB : ∀ n ≤ 0, ‖y n‖ ≤ B*exp (γ*n.natAbs))
    {m : ℤ} (hm : m ≤ 0) : y m ∈ endpoints T γ := by
  refine ⟨fun n => y (m+n),B*exp (γ*m.natAbs),by simp only [add_zero],fun n hn => ?_,fun n hn => ?_⟩
  · simp only [← add_assoc,hy (m+n) (by omega)]
  · have hB₀ : 0 ≤ B := by simpa using (norm_nonneg _).trans (hB 0 le_rfl)
    rw [mul_assoc]
    exact (hB _ (by omega)).trans (mul_le_mul_of_nonneg_left (shift_price hγ m n) hB₀)

/-- The coordinates at the final time determine any earlier term.
The same linear maps work for all slow orbits. -/
theorem Columns.decode (h : Columns T u a t) (hγ₀ : 0 ≤ γ) (hγ : t*exp γ < 1)
    (ha : ∀ i, 1 ≤ a i) :
    ∃ (D : ℕ → (I → ℝ) →L[ℝ] H) (K : ℝ), 0 ≤ K ∧ (∀ k, ‖D k‖ ≤ K) ∧
      ∀ (y : ℤ → H) (B : ℝ), (∀ n < 0, y (n+1) = T (y n)) →
        (∀ n ≤ 0, ‖y n‖ ≤ B*exp (γ*n.natAbs)) →
        ∀ k : ℕ, D k (fun i => u i (y 0)) = y (-(k:ℤ)) := by
  obtain ⟨L,hL⟩ := h.recover hγ
  let P (k : ℕ) : (I → ℝ) →L[ℝ] I → ℝ :=
    ContinuousLinearMap.pi fun i => (a i)⁻¹^k • ContinuousLinearMap.proj i
  have hP (k : ℕ) (x : I → ℝ) (i : I) : P k x i = (a i)⁻¹^k*x i := rfl
  refine ⟨fun k => L.comp (P k),‖L‖,norm_nonneg _,fun k => ?_,fun y B hy hB k => ?_⟩
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg L) fun x => ?_
    refine (L.le_opNorm (P k x)).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg L))
    apply (pi_norm_le_iff_of_nonneg (norm_nonneg x)).mpr
    intro i
    have hi := inv_pos.mpr (h.positive i)
    rw [hP,norm_mul,Real.norm_of_nonneg (pow_nonneg hi.le _)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ hi.le
      (inv_le_one_of_one_le₀ (ha i)))).trans (norm_le_pi_norm x i)
  · have he : P k (fun i => u i (y 0)) = fun i => u i (y (-(k:ℤ))) := by
      funext i
      rw [hP]
      induction k with
      | zero => simp
      | succ k ih =>
        have hs := hy (-((k+1:ℕ):ℤ)) (by omega)
        rw [show -((k+1:ℕ):ℤ)+1 = -(k:ℤ) by omega] at hs
        rw [pow_succ',mul_assoc,ih,hs,h.read,inv_mul_cancel_left₀ (h.positive i).ne']
    rw [ContinuousLinearMap.comp_apply,he]
    exact hL _ (shifted_endpoint hγ₀ hy hB (by omega))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Recursion
end
