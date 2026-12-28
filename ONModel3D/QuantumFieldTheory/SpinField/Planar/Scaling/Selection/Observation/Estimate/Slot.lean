module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Lattice
import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Flat.GaussianTensor
import ONModel3D.QuantumFieldTheory.SpinField.Critical.Growth

/-! Uniform control of the actual box-normalized moments as one Schwartz
test varies. The pressure bound is independent of the lattice spacing,
the component labels, and the cutoff used for the spatial sums. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate

open Critical NonGaussian MeasureTheory Filter
open Observation.Lattice (term value)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {n : ℕ}
    (l : Fin n → Fin 2) (f : Fin n → RealTest) (j : Fin n)

theorem summable_term (ν : ProbabilityMeasure (SpinConfiguration 2)) (a : Spacing) :
    Summable (term ν a l f) :=
  (Mesh.summable_moment_norm ν a l f).of_norm

theorem term_update (ν : ProbabilityMeasure (SpinConfiguration 2)) (a : Spacing)
    (g : RealTest) (x : Fin n → Site) :
    term ν a l (Function.update f j g) x =
      sampleCoeff ν a g (x j) *
        (∏ k ∈ Finset.univ.erase j, sampleCoeff ν a (f k) (x k)) * spinMoment ν l x := by
  unfold term
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j), Function.update_self]
  congr 2
  refine Finset.prod_congr rfl fun k hk => ?_
  rw [Function.update_of_ne (Finset.mem_erase.mp hk).1]

def slotLinear (ν : ProbabilityMeasure (SpinConfiguration 2)) (a : Spacing) :
    RealTest →ₗ[ℝ] ℝ where
  toFun g := value ν a l (Function.update f j g)
  map_add' g h := by
    unfold value
    rw [← (summable_term l _ ν a).tsum_add (summable_term l _ ν a)]
    apply tsum_congr
    intro x
    simp only [term_update, sampleCoeff, add_apply, mul_add, add_mul]
  map_smul' c g := by
    simp only [value, RingHom.id_apply, smul_eq_mul, ← tsum_mul_left]
    apply tsum_congr
    intro x
    simp only [term_update, sampleCoeff, smul_apply, smul_eq_mul]
    ring

theorem slot_bound (hν : IsFreeBoundaryState betaChi ν) :
    ∃ B : RealTest → ℝ, Continuous B ∧ B 0 = 0 ∧
      ∀ (a : Spacing) (g : RealTest), |slotLinear l f j ν a g| ≤ B g := by
  have hi := Mesh.input_of_free hν
  obtain ⟨T, hT, ht⟩ := OrderedPhase.Flat.exists_continuous_tensor n
  obtain ⟨b, hb, h0, h⟩ :=
    continuous_joint_bound hi.reflected.stationary hi.positive hi.pressure n
  let U (q : RealTest) := Function.update f j q
  have hu : Continuous U := continuous_const.update j continuous_id
  have hz : T (U 0) = 0 := by
    apply SchwartzMap.ext
    intro x
    have hzero : U 0 j (x j) = 0 := by simp [U]
    rw [ht, Finset.prod_eq_zero (Finset.mem_univ j) hzero, Complex.ofReal_zero]
    rfl
  refine ⟨fun g => b (T (U g)), hb.comp (hT.comp hu), (congrArg b hz).trans h0, ?_⟩
  intro a g
  let z := varianceUnit ν hi.positive.twoPoint_nonneg
  have hF := isLatticeField (N := 2) z
  change |value ν a l (U g)| ≤ _
  rw [value, show (∑' x, term ν a l (U g) x) = _ from
    (Mesh.hasSum_moment hF a l (U g)).tsum_eq, hF.mixedMoment_map]
  refine le_of_tendsto (tendsto_cutoff_product hF a l (U g)).abs (Eventually.of_forall fun A => ?_)
  have hc := h a A l (T (U g))
  rw [jointSum_tensor ν a A l (U g) _ (ht _), Complex.norm_real, Real.norm_eq_abs] at hc
  exact hc

/-- A single marked slot of the lattice moment, continuous on all real tests. -/
def slot (hν : IsFreeBoundaryState betaChi ν) (a : Spacing) : RealTest →L[ℝ] ℝ where
  toLinearMap := slotLinear l f j ν a
  cont := by
    obtain ⟨B, hb, h0, h⟩ := slot_bound l f j hν
    refine continuous_of_continuousAt_zero (slotLinear l f j ν a) ?_
    rw [ContinuousAt, map_zero]
    exact squeeze_zero_norm' (Eventually.of_forall fun g =>
      (Real.norm_eq_abs _).trans_le (h a g)) (hb.tendsto' 0 0 h0)

theorem slot_apply (hν : IsFreeBoundaryState betaChi ν) (a : Spacing) (g : RealTest) :
    slot l f j hν a g = value ν a l (Function.update f j g) := rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate
end
