module

public import ONModel3D.StatisticalMechanics.Cylinder.Unitary.Action
import Mathlib.Tactic

/-! Embed real square-integrable functions into the complex Hilbert
space. This includes discontinuous cutoffs as well as continuous
transfer kernels. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Unitary

open MeasureTheory Representation
open scoped InnerProductSpace ComplexConjugate

variable {N L : ℕ+} (μ : Measure (Layer N L)) (β : ℝ) {f k : Pair N L → ℝ}

def vector (hf : MemLp f 2 (law μ β)) : W μ β :=
  (hf.ofReal (K := ℂ)).toLp _

theorem vector_ae (hf : MemLp f 2 (law μ β)) :
    ⇑(vector μ β hf) =ᵐ[law μ β] fun z => (f z : ℂ) :=
  (hf.ofReal (K := ℂ)).coeFn_toLp

theorem inner_of_real {v w : W μ β}
    (hv : ⇑v =ᵐ[law μ β] fun z => (f z : ℂ)) (hw : ⇑w =ᵐ[law μ β] fun z => (k z : ℂ)) :
    ⟪v,w⟫_ℂ = ((∫ z, f z * k z ∂law μ β : ℝ) : ℂ) := by
  rw [L2.inner_def, ← integral_complex_ofReal]
  refine integral_congr_ae ?_
  filter_upwards [hv,hw] with z hz hz'
  rw [hz,hz',RCLike.inner_apply',Complex.conj_ofReal,Complex.ofReal_mul]

theorem inner_vector (hf : MemLp f 2 (law μ β)) (hk : MemLp k 2 (law μ β)) :
    ⟪vector μ β hf,vector μ β hk⟫_ℂ = ((∫ z, f z * k z ∂law μ β : ℝ) : ℂ) :=
  inner_of_real μ β (vector_ae μ β hf) (vector_ae μ β hk)

theorem norm_vector_sq (hf : MemLp f 2 (law μ β)) :
    ‖vector μ β hf‖ ^ 2 = ∫ z, f z ^ 2 ∂law μ β := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_pow]
  simp_rw [sq (f _), ← inner_vector μ β hf hf, inner_self_eq_norm_sq_to_K]
  rfl

theorem vector_sub (hf : MemLp f 2 (law μ β)) (hk : MemLp k 2 (law μ β)) :
    vector μ β (hf.sub hk) = vector μ β hf - vector μ β hk := by
  refine Lp.ext ((vector_ae μ β _).trans (Filter.EventuallyEq.trans ?_ (Lp.coeFn_sub _ _).symm))
  filter_upwards [vector_ae μ β hf, vector_ae μ β hk] with z hz hz'
  rw [Pi.sub_apply, Pi.sub_apply, hz,hz',Complex.ofReal_sub]

variable [IsProbabilityMeasure μ]

theorem vector_U_ae (g : GroupO N) (y : Square L) (hf : MemLp f 2 (law μ β)) :
    ⇑(U μ β g y (vector μ β hf)) =ᵐ[law μ β] fun z => (f (z.1,Copy.combined g y z.2) : ℂ) :=
  U_memLp μ β g y (hf.ofReal (K := ℂ))

theorem inner_U_vector (g : GroupO N) (y : Square L)
    (hf : MemLp f 2 (law μ β)) (hk : MemLp k 2 (law μ β)) :
    ⟪vector μ β hf,U μ β g y (vector μ β hk)⟫_ℂ =
      ((∫ z, f z * k (z.1,Copy.combined g y z.2) ∂law μ β : ℝ) : ℂ) :=
  inner_of_real μ β (f := f) (k := fun z => k (z.1,Copy.combined g y z.2))
    (vector_ae μ β hf) (vector_U_ae μ β g y hk)

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Unitary
end
