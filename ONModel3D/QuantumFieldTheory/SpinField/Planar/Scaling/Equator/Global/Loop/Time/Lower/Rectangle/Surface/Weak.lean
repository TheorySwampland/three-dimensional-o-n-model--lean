module

public import UniqueCFT.Entropy.WordTransport
import Mathlib.Tactic.Linarith

/-! Uniformly bounded operators commuting with a cyclic algebra are tested by
their matrix coefficients on the cyclic vector. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Far

open Filter Set ContinuousLinearMap
open UniqueCFT.Entropy.PulseWord.Algebra
open scoped Topology

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

omit [InnerProductSpace ℂ H] [CompleteSpace H] in
private theorem tendsto_zero_of_dense {D : Set H} (hD : Dense D) {f : ℕ → H → ℂ}
    {C : ℝ} (hC : 0 ≤ C) (hLip : ∀ n x y, ‖f n x - f n y‖ ≤ C * ‖x-y‖)
    (ht : ∀ x ∈ D, Tendsto (fun n => f n x) atTop (𝓝 0)) (x : H) :
    Tendsto (fun n => f n x) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hC' : 0 < C+1 := add_pos_of_nonneg_of_pos hC one_pos
  obtain ⟨y,hy,hyD⟩ := Metric.dense_iff.mp hD x ((ε/2)/(C+1)) (div_pos (half_pos hε) hC')
  have hxy : ‖x-y‖ < (ε/2)/(C+1) := by simpa only [dist_comm y x,dist_eq_norm] using Metric.mem_ball.mp hy
  have hclose : C * ‖x-y‖ < ε/2 :=
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg _)).trans_lt
      ((mul_comm (C+1) ‖x-y‖).trans_lt ((lt_div_iff₀ hC').mp hxy))
  filter_upwards [Metric.tendsto_nhds.mp (ht y hyD) (ε/2) (half_pos hε)] with n hn
  rw [dist_zero_right] at hn ⊢
  calc
    ‖f n x‖ = ‖(f n x - f n y) + f n y‖ := by rw [sub_add_cancel]
    _ ≤ C * ‖x-y‖ + ‖f n y‖ := (norm_add_le _ _).trans (add_le_add (hLip n x y) le_rfl)
    _ < ε := by linarith only [hclose,hn]

theorem weak_mem {M B : VonNeumannAlgebra H} {Ω : H} (hc : Cyclic M Ω) (hd : Apart B M)
    {Y : H →L[ℂ] H} (hy : Y ∈ M.commutant) {Z : ℕ → H →L[ℂ] H}
    (hz : ∀ n, Z n ∈ B) {L : ℝ} (hb : ∀ n, ‖Z n‖ ≤ L)
    (ht : ∀ A ∈ M, Tendsto (fun n => inner ℂ (A Ω) (Z n Ω)) atTop
      (𝓝 (inner ℂ (A Ω) (Y Ω)))) : Y ∈ B := by
  let Δ (n : ℕ) := Z n - Y
  let K := L + ‖Y‖
  have hK : 0 ≤ K := add_nonneg ((norm_nonneg _).trans (hb 0)) (norm_nonneg _)
  have hΔ (n : ℕ) : ‖Δ n‖ ≤ K := (norm_sub_le _ _).trans (add_le_add (hb n) le_rfl)
  have happ (n : ℕ) (v : H) : ‖Δ n v‖ ≤ K * ‖v‖ :=
    ((Δ n).le_opNorm v).trans (mul_le_mul_of_nonneg_right (hΔ n) (norm_nonneg _))
  have hcomm (n : ℕ) : Δ n ∈ M.commutant := sub_mem (hd (hz n)) hy
  have hOrbit (A : H →L[ℂ] H) (hA : A ∈ M) :
      Tendsto (fun n => inner ℂ (A Ω) (Δ n Ω)) atTop (𝓝 0) := by
    simpa only [Δ,sub_apply,inner_sub_right,sub_self] using
      (ht A hA).sub (tendsto_const_nhds (x := inner ℂ (A Ω) (Y Ω)))
  have hMove (n : ℕ) (A C : H →L[ℂ] H) (hC : C ∈ M) :
      inner ℂ ((star C * A) Ω) (Δ n Ω) = inner ℂ (A Ω) (Δ n (C Ω)) := by
    have he := congrArg (fun W : H →L[ℂ] H => W Ω)
      (VonNeumannAlgebra.mem_commutant_iff.mp (hcomm n) C hC)
    change C (Δ n Ω) = Δ n (C Ω) at he
    rw [ContinuousLinearMap.star_eq_adjoint, mul_apply_eq_comp, adjoint_inner_left, he]
  let D : Set H := range fun a : M => (a : H →L[ℂ] H) Ω
  have hDense : Dense D := hc
  have hLeft (y : H) (hyD : y ∈ D) (x : H) :
      Tendsto (fun n => inner ℂ x (Δ n y)) atTop (𝓝 0) := by
    apply tendsto_zero_of_dense hDense (mul_nonneg hK (norm_nonneg y)) ?_ ?_ x
    · intro n u v
      rw [← inner_sub_left, mul_comm (K * ‖y‖)]
      exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (happ n y) (norm_nonneg _))
    rcases hyD with ⟨C,rfl⟩
    rintro _ ⟨A,rfl⟩
    exact (hOrbit _ (mul_mem (star_mem C.property) A.property)).congr
      fun n => hMove n A C C.property
  have hRight (x y : H) : Tendsto (fun n => inner ℂ x (Δ n y)) atTop (𝓝 0) := by
    apply tendsto_zero_of_dense hDense (mul_nonneg (norm_nonneg x) hK) ?_
      (fun w hw => hLeft w hw x) y
    intro n u v
    rw [← inner_sub_right, ← map_sub, mul_assoc]
    exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (happ n (u-v)) (norm_nonneg _))
  have hAll (x y : H) : Tendsto (fun n => inner ℂ x (Z n y)) atTop (𝓝 (inner ℂ x (Y y))) := by
    simpa only [Δ,sub_apply,inner_sub_right,sub_add_cancel,zero_add] using
      (hRight x y).add (tendsto_const_nhds (x := inner ℂ x (Y y)))
  rw [← B.commutant_commutant]
  apply VonNeumannAlgebra.mem_commutant_iff.mpr
  intro C hC
  apply ContinuousLinearMap.ext
  intro y
  apply ext_inner_left ℂ
  intro x
  change inner ℂ x (C (Y y)) = inner ℂ x (Y (C y))
  rw [← adjoint_inner_left]
  apply tendsto_nhds_unique (hAll (C.adjoint x) y)
  refine (hAll x (C y)).congr fun n => ?_
  rw [adjoint_inner_left]
  exact congrArg (fun W : H →L[ℂ] H => inner ℂ x (W y))
    (VonNeumannAlgebra.mem_commutant_iff.mp hC _ (hz n))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Far
end
