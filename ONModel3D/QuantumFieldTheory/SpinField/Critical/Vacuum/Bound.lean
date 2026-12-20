module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Vacuum.Polarization

/-! A Cauchy-Schwarz estimate on arbitrary labelled Schwartz blocks.
On the algebraic span this is the inner product of vectors in the
common word representation. Continuity then gives the full estimate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Vacuum

open QFTInfra.Foundation QFTInfra.WightmanAxiom
open scoped InnerProductSpace

variable {d n m r s : ℕ} {Label : Type*} {W : JointDistribution d Label}

def blockSize (W : JointDistribution d Label) (l : Fin n → Label) (f : Test d n) : ℝ :=
  Real.sqrt (blockPair W l l f f).re

theorem continuous_blockSize (W : JointDistribution d Label) (l : Fin n → Label) :
    Continuous (blockSize W l) :=
  Real.continuous_sqrt.comp (Complex.continuous_re.comp
    ((continuous_blockPair W l l).comp (continuous_id.prodMk continuous_id)))

@[simp] theorem blockSize_zero (W : JointDistribution d Label) (l : Fin n → Label) :
    blockSize W l 0 = 0 := by
  simp [blockSize,blockPair]

def spanVector (hp : JointPositiveDefinite W) (l : Fin n → Label) (a : Fin r → ℂ)
    (u : Fin r → Fin n → Window d) : (wordGram W (hermitian_of_joint hp) hp).Space :=
  ∑ i, a i • (wordGram W (hermitian_of_joint hp) hp).vector (make l (u i))

theorem spanVector_inner (hp : JointPositiveDefinite W) (l : Fin n → Label) (b : Fin m → Label)
    (a : Fin r → ℂ) (c : Fin s → ℂ) (u : Fin r → Fin n → Window d)
    (v : Fin s → Fin m → Window d) :
    ⟪spanVector hp l a u,spanVector hp b c v⟫_ℂ =
      blockPair W l b (∑ i, a i • SchwartzMap.productTensor (u i))
        (∑ j, c j • SchwartzMap.productTensor (v j)) := by
  rw [blockPair_expansion]
  simp only [spanVector,sum_inner,inner_smul_left]
  simp only [inner_sum,inner_smul_right,Gram.inner_vector,Finset.mul_sum,mul_assoc]
  rfl

theorem norm_spanVector (hp : JointPositiveDefinite W) (l : Fin n → Label)
    (a : Fin r → ℂ) (u : Fin r → Fin n → Window d) :
    ‖spanVector hp l a u‖ = blockSize W l (∑ i, a i • SchwartzMap.productTensor (u i)) := by
  rw [norm_eq_sqrt_re_inner (𝕜 := ℂ),spanVector_inner]
  rfl

theorem blockPair_bound (hp : JointPositiveDefinite W) (l : Fin n → Label) (b : Fin m → Label)
    (f : Test d n) (g : Test d m) :
    ‖blockPair W l b f g‖ ≤ blockSize W l f * blockSize W b g := by
  let S := (tensorSpan d n : Set (Test d n)) ×ˢ (tensorSpan d m : Set (Test d m))
  have hd : Dense S := (dense_tensorSpan d n).prod (dense_tensorSpan d m)
  have hc : IsClosed {x : Test d n × Test d m |
      ‖blockPair W l b x.1 x.2‖ ≤ blockSize W l x.1 * blockSize W b x.2} :=
    isClosed_le (continuous_blockPair W l b).norm
      (((continuous_blockSize W l).comp continuous_fst).mul
        ((continuous_blockSize W b).comp continuous_snd))
  refine (hc.closure_subset_iff (s := S)).mpr ?_ (hd (f,g))
  rintro ⟨x,y⟩ ⟨hx,hy⟩
  obtain ⟨r,a,u,rfl⟩ := tensorSpan_expansion hx
  obtain ⟨s,c,v,rfl⟩ := tensorSpan_expansion hy
  simpa only [Set.mem_ofPred_eq,spanVector_inner,norm_spanVector] using
    norm_inner_le_norm (𝕜 := ℂ) (spanVector hp l a u) (spanVector hp b c v)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Vacuum
end
