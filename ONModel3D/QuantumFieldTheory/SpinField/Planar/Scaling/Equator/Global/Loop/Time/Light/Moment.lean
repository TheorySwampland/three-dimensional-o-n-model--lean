module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Lift

/-! # Mixed and marginal readings of local matrix words -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light

open Filter MeasureTheory Set
open UniqueCFT.Entropy
open Kosaki Mutual PulseWord.Algebra
open scoped Topology ENNReal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Ω : H} {A B P Q X : VonNeumannAlgebra H}
    {ι : Type*} {I J : ι → Type*} [∀ i, Fintype (I i)] [∀ i, Fintype (J i)]
    {l : Filter ι} {ρ : ∀ i, Matrix (I i × J i) (I i × J i) ℝ}

open Matrix
open scoped Kronecker TensorProduct

namespace Lift

structure Moments (l : Filter ι) (ρ : ∀ i, Matrix (I i × J i) (I i × J i) ℝ)
    (Ω : H) (u : Trial A B)
    (X : ∀ i, Fin u.n → Matrix (I i) (I i) ℂ)
    (Y : ∀ i, Fin u.n → Matrix (J i) (J i) ℂ) : Prop where
  linear : ∀ j, Tendsto (fun i => expect (ρ i) (X i j ⊗ₖ Y i j)) l
    (𝓝 (inner ℂ Ω (u.left j (u.right j Ω))))
  joint : ∀ j k, Tendsto (fun i =>
    expect (ρ i) ((star (X i j) * X i k) ⊗ₖ (star (Y i j) * Y i k))) l
    (𝓝 (inner ℂ (u.left j (u.right j Ω)) (u.left k (u.right k Ω))))
  left : ∀ j k, Tendsto (fun i => expect (traceRight (ρ i)) (X i j * star (X i k))) l
    (𝓝 (inner ℂ ((star (u.left j)) Ω) ((star (u.left k)) Ω)))
  right : ∀ j k, Tendsto (fun i => expect (traceLeft (ρ i)) (Y i j * star (Y i k))) l
    (𝓝 (inner ℂ ((star (u.right j)) Ω) ((star (u.right k)) Ω)))

theorem Moments.converge {u : Trial A B} {X : ∀ i, Fin u.n → Matrix (I i) (I i) ℂ}
    {Y : ∀ i, Fin u.n → Matrix (J i) (J i) ℂ} (h : Moments l ρ Ω u X Y) :
    Tendsto (fun i => ((∑ j, expect (ρ i) (X i j ⊗ₖ Y i j)).re,
      (∑ j, ∑ k, expect (ρ i) ((star (X i j) * X i k) ⊗ₖ (star (Y i j) * Y i k))).re,
      (∑ j, ∑ k, expect (traceRight (ρ i)) (X i j * star (X i k)) *
        expect (traceLeft (ρ i)) (Y i j * star (Y i k))).re)) l (𝓝 (trialData Ω u)) := by
  have h₁ := tendsto_finsetSum Finset.univ (fun j _ => h.linear j)
  have h₂ := tendsto_finsetSum Finset.univ (fun j _ =>
    tendsto_finsetSum Finset.univ (fun k _ => h.joint j k))
  have h₃ := tendsto_finsetSum Finset.univ (fun j _ =>
    tendsto_finsetSum Finset.univ (fun k _ => (h.left j k).mul (h.right j k)))
  have he : trialData Ω u = ((inner ℂ Ω (u.joint Ω)).re,
      (inner ℂ (u.joint Ω) (u.joint Ω)).re,
      (inner ℂ (u.reference Ω) (u.reference Ω)).re) := by
    exact Prod.ext rfl (Prod.ext (inner_self_eq_norm_sq (𝕜 := ℂ) (u.joint Ω)).symm
      (inner_self_eq_norm_sq (𝕜 := ℂ) (u.reference Ω)).symm)
  rw [he]
  simp only [Trial.joint,Trial.reference,sum_inner]
  simp only [inner_sum,TensorProduct.inner_tmul]
  exact (Complex.continuous_re.continuousAt.tendsto.comp h₁).prodMk_nhds
    ((Complex.continuous_re.continuousAt.tendsto.comp h₂).prodMk_nhds
      (Complex.continuous_re.continuousAt.tendsto.comp h₃))

end Lift
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light
end
