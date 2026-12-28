module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Mixing.Borel

/-! Join an arbitrary bounded Borel probe to a continuous right
insertion by translating both to the actual zero plane. The two
distances need not be equal. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior

open MeasureTheory Filter
open StatisticalMechanics hiding move
open PhaseDiagram
open Stress.Fixed (Observable IsBoundedObservable prediction)
open Wall (vacuum)
open NonGaussian (betaChi)
open scoped Topology

open Detection.Positive (Kernel square read transpose)
open Detection.Positive.Transfer (move preserving)
open Detection.Positive.Opposite (turn reverse predict_transpose)
open Detection.Positive.Cross (Space wave)
open Detection.Mixing (borel borel_wave borel_zero bounded_square)
open CenterPlane (measurable_observed)
open Stiffness.Markov (reindex reindex_symm mirror integral_mirror_mul)
open Stress.Fixed.Construction.Displacement (coord_le)
open QFTInfra.Lattice.MaximalCorrelation (axisReflection)
open scoped InnerProductSpace

variable {p a r h : ℕ} {X : Observable}

def center (p : ℕ) : Site := Pi.single 2 (p:ℤ)

theorem shifted_integral (p : ℕ) (F : Observable) :
    (∫ σ, F (shift (center p) σ) ∂vacuum) = ∫ σ, F σ ∂vacuum := by
  have hm : MeasurableEmbedding (reindex (N := 2) (move p)) :=
    (reindex (move p)).continuous.measurableEmbedding
      (Function.LeftInverse.injective (reindex_symm _))
  exact (preserving _).integral_comp hm F

theorem turn_center (p : ℕ) (σ : SpinConfiguration 2) :
    turn (shift (center p) σ) = reindex (move p).symm (turn σ) := by
  funext x
  refine congrArg σ ?_
  change center p + mirror 2 0 x = mirror 2 0 ((move p).symm x)
  ext j
  by_cases he : j = 2
  · subst j
    rw [Pi.add_apply,Stiffness.Markov.mirror_apply,Stiffness.Markov.mirror_apply]
    simp [center,move,add_comm]
  change (center p) j + (Function.update x 2 (2*0 - x 2)) j =
    (Function.update ((move p).symm x) 2 (2*0 - ((move p).symm x) 2)) j
  simp [center,move,he]

theorem move_bound (hx : IsBoundedObservable X) (p : ℕ) :
    IsBoundedObservable (X ∘ reindex (move p).symm) := by
  obtain ⟨C,hC⟩ := hx.2
  exact ⟨hx.1.comp (reindex (move p).symm).continuous.measurable,C,fun _ => hC _⟩

theorem move_lower (hx : DependsOn X (Stiffness.Markov.lower 2 (p:ℤ))) :
    DependsOn (X ∘ reindex (move p).symm) (Stiffness.Markov.lower 2 (0:ℤ)) := by
  intro σ τ he
  apply hx
  intro x h
  refine he ((move p).symm x) ?_
  change ((move p).symm x) 2 ≤ (0:ℤ)
  change x 2 ≤ (p:ℤ) at h
  simp [move]
  omega

theorem split_plane (hX : IsBoundedObservable X)
    (hx : DependsOn X (Stiffness.Markov.lower 2 (p:ℤ)))
    {Y : Wall.Observable} (hy : DependsOn Y (Stiffness.Markov.lower 2 (a:ℤ))) :
    (∫ σ, X (reindex (move p).symm σ) * reverse Y (shift (center a) σ) ∂vacuum) =
      ⟪borel p X,wave a Y⟫_ℝ := by
  have hY := IsBoundedObservable.of_continuous Y.continuous
  have h₁ := move_bound hX p
  have h₂ := move_bound hY a
  have ht := integral_mirror_mul NonGaussian.Threshold.betaChi_pos
    Detection.Positive.Transfer.phase (bounded_square h₂)
    (measurable_observed h₂.1 (move_lower hy)).stronglyMeasurable
    (bounded_square h₁) (measurable_observed h₁.1 (move_lower hx)).stronglyMeasurable
  rw [← borel_wave,L2.inner_def]
  refine Eq.trans ?_ (ht.trans ?_)
  · refine integral_congr_ae (.of_forall fun σ => ?_)
    change X _ * Y (turn (shift (center a) σ)) = _
    rw [turn_center,mul_comm]
    rfl
  refine integral_congr_ae ?_
  filter_upwards [borel_zero hX p,borel_zero hY a] with σ h₃ h₄
  rw [Real.inner_apply,h₃,h₄,mul_comm]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior
