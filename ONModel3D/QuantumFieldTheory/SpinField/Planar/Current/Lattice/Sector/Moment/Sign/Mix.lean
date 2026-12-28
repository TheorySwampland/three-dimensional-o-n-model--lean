module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Band.Sign.Coordinate

/-!
# Amplitudes held on a set and averaged elsewhere

The product law of the amplitudes is unchanged when both colors are
exchanged, and it is the average of the laws with prescribed values on a set.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Sector.Moment.Sign

open Critical.AxialComparison
open Stress.Fixed.Gap.Arm.Band.Sign
open ConstructiveQFT.Model.Ising3D.ScalingLimit.FiniteSpin
open StatisticalMechanics StatisticalMechanics.PhaseDiagram Filter MeasureTheory NonGaussian
open scoped Topology unitInterval

variable {V : Type}

theorem otherBlock_twice (u : V → I) : otherBlock (otherBlock u) = u :=
  funext fun _ => unitInterval.symm_symm _

/-- The values c on D and the values u outside. -/
def mix [DecidableEq V] (D : Finset V) (c u : V → I) (i : V) : I := if i ∈ D then c i else u i

variable [DecidableEq V]

theorem mix_other (D : Finset V) (c u : V → I) :
    otherBlock (mix D c u) = mix D (otherBlock c) (otherBlock u) := by
  funext i
  by_cases h : i ∈ D <;> simp [otherBlock, mix, h]

theorem continuous_mix (D : Finset V) :
    Continuous (fun p : (V → I) × (V → I) => mix D p.1 p.2) := by
  refine continuous_pi fun i => ?_
  by_cases h : i ∈ D
  · simp only [mix, ite_eq_left h]
    fun_prop
  · simp only [mix, ite_eq_right h]
    fun_prop

theorem symm_preserving : MeasurePreserving unitInterval.symm amplitudePrior amplitudePrior := by
  let U := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap (1 : Fin (2 : ℕ+)) 0)
  have he : unitInterval.symm ∘ squaredAmplitude = squaredAmplitude ∘ rotateSpin U := by
    funext s
    apply Subtype.ext
    change (unitInterval.symm (squaredAmplitude s)).val =
      s.val (Equiv.swap (1 : Fin (2 : ℕ+)) 0 0) ^ 2
    rw [Equiv.swap_apply_right, unitInterval.coe_symm_eq]
    change 1 - s.val 0 ^ 2 = _
    linarith only [planar_squares s]
  have hc := continuous_squaredAmplitude.measurable
  refine ⟨unitInterval.continuous_symm.measurable, ?_⟩
  rw [amplitudePrior, Measure.map_map unitInterval.continuous_symm.measurable hc, he,
    ← Measure.map_map hc (rotateSpin U).measurable, (rotateSpin_measurePreserving U).map_eq]

variable [Fintype V] {F : (V → I) → ℝ}

omit [DecidableEq V] in
theorem mean_other (hF : Continuous F) : mean (fun u => F (otherBlock u)) = mean F := by
  have hp : MeasurePreserving (otherBlock (V := V)) (Measure.pi fun _ => amplitudePrior)
      (Measure.pi fun _ => amplitudePrior) :=
    measurePreserving_pi _ _ (f := fun _ => unitInterval.symm) (fun _ => symm_preserving)
  unfold mean
  rw [← integral_map hp.aemeasurable hF.aestronglyMeasurable, hp.map_eq]

theorem mean_mix (D : Finset V) (hF : Continuous F) :
    mean (fun c => mean (fun u => F (mix D c u))) = mean F := by
  have h₁ := (measurePreserving_arrowProdEquivProdArrow I I V
    (fun _ => amplitudePrior) (fun _ => amplitudePrior)).symm
  have h₂ : MeasurePreserving (fun (p : V → I × I) i => if i ∈ D then (p i).1 else (p i).2)
      (Measure.pi fun _ => amplitudePrior.prod amplitudePrior)
      (Measure.pi fun _ => amplitudePrior) := by
    refine measurePreserving_pi _ _ 
      (f := fun i (p : I × I) => if i ∈ D then p.1 else p.2) (fun i => ?_)
    by_cases h : i ∈ D
    · simp only [ite_eq_left h]
      exact measurePreserving_fst
    · simp only [ite_eq_right h]
      exact measurePreserving_snd
  have hp : MeasurePreserving (fun p : (V → I) × (V → I) => mix D p.1 p.2)
      ((Measure.pi fun _ => amplitudePrior).prod (Measure.pi fun _ => amplitudePrior))
      (Measure.pi fun _ => amplitudePrior) := h₂.comp h₁
  have he := integral_map hp.aemeasurable (f := F) hF.aestronglyMeasurable
  rw [hp.map_eq] at he
  unfold mean
  rw [he]
  exact (integral_prod (fun p : (V → I) × (V → I) => F (mix D p.1 p.2))
    ((hF.comp (continuous_mix D)).integrable_of_hasCompactSupport (.of_compactSpace _))).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Sector.Moment.Sign
end
