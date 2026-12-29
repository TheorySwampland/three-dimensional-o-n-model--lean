module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Record

/-! Pass the three scalar moments of a fixed-length product test
to the uncompressed space. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer

open Filter Matrix MeasureTheory Set
open UniqueCFT.Entropy UniqueCFT.Entropy.Kosaki UniqueCFT.Entropy.Mutual
open scoped Matrix.Norms.L2Operator MatrixOrder Topology Kronecker

open PulseWord.Algebra
open Loop.Time.Light.Lift (expect triple sum_triple)
open scoped TensorProduct

namespace Record

section Matrix

variable {D L : Type*} [Fintype D] [Fintype L]

omit [Fintype D] [Fintype L] in
theorem cast_pack {n : ℕ} (f : Fin n → Matrix D D ℝ)
    (g : Fin n → Matrix L L ℝ) :
    (pack f g).map Complex.ofReal =
      ∑ j, (f j).map Complex.ofReal ⊗ₖ (g j).map Complex.ofReal := by
  ext ⟨i,j⟩ ⟨k,l⟩
  simp [pack,Matrix.sum_apply]

private theorem cast_mul (x y : Matrix D D ℝ) :
    x.map Complex.ofReal * y.map Complex.ofReal = (x*y).map Complex.ofReal := by
  ext i j
  simp [Matrix.mul_apply]

omit [Fintype D] in
private theorem cast_star (x : Matrix D D ℝ) :
    star (x.map Complex.ofReal) = xᵀ.map Complex.ofReal := by
  ext i j
  simp [Matrix.star_apply]

private theorem cast_trace (ρ x : Matrix D D ℝ) :
    (expect ρ (x.map Complex.ofReal)).re = (ρ * x).trace := by
  simp [expect,cast_mul,Matrix.trace]

theorem objective_eq (ρ : Matrix (D × L) (D × L) ℝ)
    (X : Matrix (D × L) (D × L) ℝ) (t : ℝ) :
    objective ρ (product ρ) t X =
      let v := triple ρ (X.map Complex.ofReal)
      2*v.1 - (t*v.2.1 + v.2.2) := by
  simp only [triple,cast_star,cast_mul,cast_trace,objective]

end Matrix

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {A B : VonNeumannAlgebra H} {Ω : H}
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {ι : Type*} {I J : ι → Type*} [∀ i, Fintype (I i)] [∀ i, Fintype (J i)]
  {n : ℕ} {l : Filter ι} {ρ : ∀ i, Matrix (I i × J i) (I i × J i) ℝ}
  {X : ∀ i, Fin n → Matrix (I i) (I i) ℝ}
  {Y : ∀ i, Fin n → Matrix (J i) (J i) ℝ}

variable (h : Record l ρ Ω A B X Y E)

include h

theorem moments :
    Tendsto (fun i => triple (ρ i) ((pack (X i) (Y i)).map Complex.ofReal)) l
      (𝓝 ((inner ℂ Ω (∑ j, h.a j (h.b j Ω))).re,
        ‖∑ j, h.z j‖ ^ 2, ‖∑ j, (h.x j) ⊗ₜ[ℂ] (h.y j)‖ ^ 2)) := by
  have h₁ := tendsto_finsetSum Finset.univ (fun j _ => h.linear j)
  have h₂ := tendsto_finsetSum Finset.univ (fun j _ =>
    tendsto_finsetSum Finset.univ (fun k _ => h.joint j k))
  have h₃ := tendsto_finsetSum Finset.univ (fun j _ =>
    tendsto_finsetSum Finset.univ (fun k _ => (h.left j k).mul (h.right j k)))
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ) (∑ j, h.z j),
    ← inner_self_eq_norm_sq (𝕜 := ℂ) (∑ j, h.x j ⊗ₜ[ℂ] h.y j)]
  simp only [cast_pack,sum_triple,sum_inner]
  simp only [inner_sum,TensorProduct.inner_tmul]
  exact (Complex.continuous_re.continuousAt.tendsto.comp h₁).prodMk_nhds
    ((Complex.continuous_re.continuousAt.tendsto.comp h₂).prodMk_nhds
      (Complex.continuous_re.continuousAt.tendsto.comp h₃))

theorem objective_limit (t : ℝ) :
    Tendsto (fun i => objective (ρ i) (product (ρ i)) t (pack (X i) (Y i))) l
      (𝓝 (2*(inner ℂ Ω (∑ j, h.a j (h.b j Ω))).re -
        (t*‖∑ j, h.z j‖ ^ 2 + ‖∑ j, (h.x j) ⊗ₜ[ℂ] (h.y j)‖ ^ 2))) := by
  simp only [objective_eq]
  exact (h.moments.fst_nhds.const_mul 2).sub
    ((h.moments.snd_nhds.fst_nhds.const_mul t).add h.moments.snd_nhds.snd_nhds)

end Record

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer
end
