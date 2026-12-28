module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay.Wire
public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Orientation

/-! True relative-angle modes of a window. The conditioned density is
normalized at every exterior, so the zero mode has mass one separately
for each outer template. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay

open MeasureTheory StatisticalMechanics PhaseDiagram LayerBridge.Exterior

variable {β : ℝ} {μ : ProbabilityMeasure (SpinConfiguration 2)} {D C : Finset Site}

/-- Simultaneous rotation of a given exterior spin table. -/
def turn (z : Circle) (σ : SpinConfiguration 2) : SpinConfiguration 2 :=
  fun x => XY.point.symm (z * XY.point (σ x))

theorem continuous_turn : Continuous (Function.uncurry turn) :=
  continuous_pi fun x => XY.point.symm.continuous.comp (continuous_fst.mul
    (XY.point.continuous.comp ((continuous_apply x).comp continuous_snd)))

theorem turn_rotate (z : Circle) (σ : SpinConfiguration 2) :
    turn z σ = rotateConfig (XY.spinMul z) σ := by
  funext x
  apply XY.point.injective
  exact (XY.point.apply_symm_apply _).trans (XY.point_rotate z (σ x)).symm

theorem turn_one (σ : SpinConfiguration 2) : turn 1 σ = σ := by
  funext x
  simp [turn]

/-- The real Fourier modes of the actual conditional window density,
obtained by rotating the exterior. -/
def mode (β : ℝ) (μ : ProbabilityMeasure (SpinConfiguration 2)) (D C : Finset Site)
    (n : ℕ) (σ : SpinConfiguration 2) (y : Pattern 2 C) : ℝ :=
  ∫ z : Circle, XY.re (z ^ n) * channel β μ D C (turn z σ) y ∂XY.uniform

/-- Template density after forgetting the common rotation. -/
def ground (β : ℝ) (μ : ProbabilityMeasure (SpinConfiguration 2)) (D C : Finset Site)
    (σ : SpinConfiguration 2) (y : Pattern 2 C) : ℝ :=
  mode β μ D C 0 σ y

theorem ground_eq (β : ℝ) (μ : ProbabilityMeasure (SpinConfiguration 2)) (D C : Finset Site)
    (σ : SpinConfiguration 2) (y : Pattern 2 C) :
    ground β μ D C σ y = ∫ z, channel β μ D C (turn z σ) y ∂XY.uniform := by
  simp [ground, mode, XY.re]

theorem joint_mode (β : ℝ) (μ : ProbabilityMeasure (SpinConfiguration 2)) (D C : Finset Site)
    (n : ℕ) : Continuous (mode β μ D C n).uncurry := by
  let f (p : SpinConfiguration 2 × Pattern 2 C) (z : Circle) :=
    XY.re (z ^ n) * channel β μ D C (turn z p.1) p.2
  have hc : Continuous f.uncurry :=
    (XY.continuous_re.comp (continuous_snd.pow n)).mul
      ((continuous_ratio β D C μ).comp
        ((continuous_turn.comp (continuous_snd.prodMk (continuous_fst.comp continuous_fst))).prodMk
          (continuous_snd.comp continuous_fst)))
  simpa only [Measure.restrict_univ] using!
    continuous_parametric_integral_of_continuous (μ := XY.uniform) hc isCompact_univ

theorem joint_ground (β : ℝ) (μ : ProbabilityMeasure (SpinConfiguration 2)) (D C : Finset Site) :
    Continuous (ground β μ D C).uncurry := joint_mode _ _ _ _ 0

theorem ground_pos (β : ℝ) (μ : ProbabilityMeasure (SpinConfiguration 2)) (D C : Finset Site)
    (σ : SpinConfiguration 2) (y : Pattern 2 C) : 0 < ground β μ D C σ y := by
  rw [ground_eq]
  have hc : Continuous fun z => channel β μ D C (turn z σ) y :=
    (continuous_ratio β D C μ).comp
      ((continuous_turn.comp (continuous_id.prodMk continuous_const)).prodMk continuous_const)
  exact integral_pos_of_integrable_nonneg_ne_zero hc
    (hc.integrable_of_hasCompactSupport (.of_compactSpace _))
    (fun z => (channel_pos _ _ _ _ _ _).le) (x := 1) (channel_pos _ _ _ _ _ _).ne'

theorem ground_mass (hμ : ResamplesWindow β C μ) (hC : C ⊆ D) (σ : SpinConfiguration 2) :
    (∫ y, ground β μ D C σ y ∂base μ C) = 1 := by
  let f (y : Pattern 2 C) (z : Circle) := channel β μ D C (turn z σ) y
  have hc : Continuous f.uncurry := (continuous_ratio β D C μ).comp
    ((continuous_turn.comp (continuous_snd.prodMk continuous_const)).prodMk continuous_fst)
  simp_rw [ground_eq]
  change (∫ y, ∫ z, f y z ∂XY.uniform ∂base μ C) = _
  rw [integral_integral_swap (hc.integrable_of_hasCompactSupport (.of_compactSpace _))]
  simp [f, channel_mass hμ hC]

def aligned (C : Finset Site) : Pattern 2 C := fun _ => XY.axis

/-- The zero-mode normalizing constant when both ends are aligned. -/
def peak (β : ℝ) (μ : ProbabilityMeasure (SpinConfiguration 2)) (D C : Finset Site) : ℝ :=
  ground β μ D C XY.aligned (aligned C)

theorem peak_pos (β : ℝ) (μ : ProbabilityMeasure (SpinConfiguration 2)) (D C : Finset Site) :
    0 < peak β μ D C := ground_pos _ _ _ _ _ _

def harmonic (β : ℝ) (μ : ProbabilityMeasure (SpinConfiguration 2)) (D C : Finset Site)
    (n : ℕ) : ℝ :=
  mode β μ D C n XY.aligned (aligned C) / peak β μ D C

/-- Normalized outer vector of the rank-one approximation. -/
def signal (β : ℝ) (μ : ProbabilityMeasure (SpinConfiguration 2)) (D C : Finset Site)
    (σ : SpinConfiguration 2) (i : Fin 2) : ℝ :=
  (∫ u : Spin 2, u.val i * channel β μ D C σ (fun _ => u) ∂sphereLaw 2) /
    (peak β μ D C * harmonic β μ D C 1)

theorem continuous_signal (β : ℝ) (μ : ProbabilityMeasure (SpinConfiguration 2))
    (D C : Finset Site) (i : Fin 2) : Continuous fun σ => signal β μ D C σ i := by
  let f (σ : SpinConfiguration 2) (u : Spin 2) :=
    u.val i * channel β μ D C σ (fun _ => u)
  have hu : Continuous fun u : Spin 2 => u.val i :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp continuous_subtypeVal
  have hc : Continuous f.uncurry :=
    (hu.comp continuous_snd).mul ((continuous_ratio β D C μ).comp
      (continuous_fst.prodMk (continuous_pi fun _ => continuous_snd)))
  have hi : Continuous fun σ => ∫ u, f σ u ∂sphereLaw 2 := by
    simpa only [Measure.restrict_univ] using
      continuous_parametric_integral_of_continuous (μ := sphereLaw 2) hc isCompact_univ
  exact hi.div_const _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay
end
