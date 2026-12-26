module

public import ONModel3D.StatisticalMechanics.Cylinder.Spectral.Basis

/-! Both iterates contribute their transfer powers to the same energy.
The remaining diagonal pairing is the trace of the symmetry on that level. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Spectral

open MeasureTheory Filter FixedCenter
open Vacuum (law K B Space T lift)
open scoped InnerProductSpace ComplexConjugate Topology

variable {N L : ℕ+} {β b E : ℝ}

theorem strip_product (hb : 0 < b) (j k : ℕ) (s v : Layer N L)
    (a : room N L β (value b E)) :
    ⟪part β (value b E) (strip N L β j v),a⟫_ℂ *
      ⟪a,part β (value b E) (strip N L β k s)⟫_ℂ =
    value b E ^ (j+k+2) * (conj (wave hb a s) * wave hb a v) := by
  rw [← inner_conj_symm a,inner_wave hb,inner_wave hb,map_mul,map_pow,value_real]
  ring

theorem read_eq (hb : 0 < b) (j k : ℕ) (u : Layer N L ≃ₜ Layer N L)
    (hu : MeasurePreserving u (law N L) (law N L))
    (hk : ∀ s t, kernel β (u s) (u t) = kernel β s t) (E : ℝ) :
    read β j k u (value b E) =
      value b E ^ (j+k+2) * LinearMap.trace ℂ _ (block u hu hk b E) := by
  have : FiniteDimensional ℂ (room N L β (value b E)) :=
    ContinuousLinearMap.finite_dimensional_eigenspace
      (Vacuum.compact_T N L β) _ (value_ne hb E)
  let a := stdOrthonormalBasis ℂ (room N L β (value b E))
  let f := fun i => wave hb (a i)
  have hi (i) : Integrable (fun s => conj (f i s) * f i (u s)) (law N L) :=
    Large.Charge.integrable_of_continuous _
      ((Complex.continuous_conj.comp (f i).continuous).mul ((f i).continuous.comp u.continuous))
  have he (s : Layer N L) :
      ⟪part β (value b E) (strip N L β j (u s)),part β (value b E) (strip N L β k s)⟫_ℂ =
        value b E ^ (j+k+2) * ∑ i, conj (f i s) * f i (u s) := by
    rw [← a.sum_inner_mul_inner, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => strip_product hb j k s (u s) (a i)
  unfold read
  simp_rw [he]
  rw [integral_const_mul,integral_finsetSum _ (fun i _ => hi i),trace_eq hb a]
  rfl

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Spectral
end
