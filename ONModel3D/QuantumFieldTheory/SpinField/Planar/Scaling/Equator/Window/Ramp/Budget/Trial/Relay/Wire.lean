module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay.Basic
public import ONModel3D.StatisticalMechanics.LayerBridge.Exterior.Kernel
public import ONModel3D.StatisticalMechanics.LayerBridge.Exterior.Marginal
import ONModel3D.StatisticalMechanics.PhaseDiagram.Orthogonal
import Mathlib.Tactic.Linarith

/-! The exact window density for each exterior and the common first
harmonic of a single wired spin. Both use the original window marginal.
Only the resampling identity on that window is required. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay

open MeasureTheory StatisticalMechanics LayerBridge.Exterior PhaseDiagram

variable {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration 2)} {D A : Finset Site}

/-- The unconditioned window law. -/
abbrev base (ν : ProbabilityMeasure (SpinConfiguration 2)) (A : Finset Site) :=
  ν.toMeasure.map (read A)

/-- Full conditional window density for the specified exterior. -/
def channel (β : ℝ) (ν : ProbabilityMeasure (SpinConfiguration 2)) (D A : Finset Site)
    (σ : SpinConfiguration 2) (x : Pattern 2 A) : ℝ := ratio β D A ν (σ,x)

theorem channel_pos (β : ℝ) (ν : ProbabilityMeasure (SpinConfiguration 2)) (D A : Finset Site)
    (σ : SpinConfiguration 2) (x : Pattern 2 A) : 0 < channel β ν D A σ x :=
  ratio_pos _ _ _ _ _

theorem continuous_channel (β : ℝ) (ν : ProbabilityMeasure (SpinConfiguration 2))
    (D A : Finset Site) (σ : SpinConfiguration 2) :
    Continuous (channel β ν D A σ) := continuous_curry σ (continuous_ratio _ _ _ _)

theorem integral_channel (hν : ResamplesWindow β A ν) (hA : A ⊆ D) (σ : SpinConfiguration 2)
    {F : Pattern 2 A → ℝ} (hF : Continuous F) :
    (∫ x, F x * channel β ν D A σ x ∂base ν A) =
      ∫ τ, F (read A τ) ∂(updateLaw β D σ).toMeasure :=
  integral_ratio hν D σ (updates_kernel β hA σ).window ⟨_,hF⟩

theorem channel_mass (hν : ResamplesWindow β A ν) (hA : A ⊆ D) (σ : SpinConfiguration 2) :
    (∫ x, channel β ν D A σ x ∂base ν A) = 1 := by
  simpa using integral_channel hν hA σ (continuous_const (y := (1 : ℝ)))

/-- Twice the first harmonic of the wired exterior, relative to the
unconditional window law. The factor two goes in the density coefficient. -/
def wire (β : ℝ) (ν : ProbabilityMeasure (SpinConfiguration 2)) (D A : Finset Site)
    (x : Pattern 2 A) (i : Fin 2) : ℝ :=
  2 * ∫ u : Spin 2, u.val i * channel β ν D A (fun _ => u) x ∂sphereLaw 2

private theorem continuous_spin_coord (i : Fin 2) : Continuous fun u : Spin 2 => u.val i :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp continuous_subtypeVal

private theorem continuous_joint (β : ℝ) (ν : ProbabilityMeasure (SpinConfiguration 2))
    (D A : Finset Site) (i : Fin 2) :
    Continuous fun p : Pattern 2 A × Spin 2 =>
      p.2.val i * channel β ν D A (fun _ => p.2) p.1 :=
  ((continuous_spin_coord i).comp continuous_snd).mul ((continuous_ratio β D A ν).comp
    ((continuous_pi fun _ => continuous_snd).prodMk continuous_fst))

theorem continuous_wire (β : ℝ) (ν : ProbabilityMeasure (SpinConfiguration 2))
    (D A : Finset Site) (i : Fin 2) : Continuous fun x => wire β ν D A x i := by
  let f (x : Pattern 2 A) (u : Spin 2) := u.val i * channel β ν D A (fun _ => u) x
  have hc : Continuous f.uncurry := continuous_joint _ _ _ _ _
  have hi : Continuous fun x => ∫ u, f x u ∂sphereLaw 2 := by
    simpa only [Measure.restrict_univ] using
      continuous_parametric_integral_of_continuous (μ := sphereLaw 2) hc isCompact_univ
  exact continuous_const.mul hi

/-- Test the same wired law at every choice of inner window. -/
theorem integral_wire (hν : ResamplesWindow β A ν) (hA : A ⊆ D)
    {F : Pattern 2 A → ℝ} (hF : Continuous F) (i : Fin 2) :
    (∫ x, F x * wire β ν D A x i ∂base ν A) =
      2 * ∫ u : Spin 2, u.val i * (∫ τ, F (read A τ) ∂(updateLaw β D (fun _ => u)).toMeasure)
        ∂sphereLaw 2 := by
  let g (x : Pattern 2 A) (u : Spin 2) :=
    F x * (u.val i * channel β ν D A (fun _ => u) x)
  have hc : Continuous g.uncurry :=
    (hF.comp continuous_fst).mul (continuous_joint β ν D A i)
  calc
    _ = 2 * ∫ x, ∫ u, g x u ∂sphereLaw 2 ∂base ν A := by
      simp only [g, wire, integral_const_mul, mul_left_comm (F _) 2]
    _ = 2 * ∫ u, ∫ x, g x u ∂base ν A ∂sphereLaw 2 := by
      rw [integral_integral_swap (hc.integrable_of_hasCompactSupport (.of_compactSpace _))]
    _ = _ := by
      congr 1
      apply integral_congr_ae
      refine ae_of_all _ fun u => ?_
      dsimp only
      erw [← integral_channel hν hA (fun _ => u) hF, ← integral_const_mul]
      apply integral_congr_ae
      exact ae_of_all _ fun _ => mul_left_comm _ _ _

theorem wire_zero (hν : ResamplesWindow β A ν) (hA : A ⊆ D) (i : Fin 2) :
    (∫ x, wire β ν D A x i ∂base ν A) = 0 := by
  have hz : (∫ u : Spin 2, u.val i ∂sphereLaw 2) = 0 := by
    let U : SpinSpace 2 ≃ₗᵢ[ℝ] SpinSpace 2 := LinearIsometryEquiv.neg ℝ
    have he := (rotateSpin_measurePreserving U).integral_comp (rotateSpin U).measurableEmbedding
      (fun u => u.val i)
    change (∫ u : Spin 2, -u.val i ∂sphereLaw 2) = _ at he
    rw [integral_neg] at he
    linarith
  simpa [hz] using integral_wire hν hA (continuous_const (y := (1 : ℝ))) i

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay
end
