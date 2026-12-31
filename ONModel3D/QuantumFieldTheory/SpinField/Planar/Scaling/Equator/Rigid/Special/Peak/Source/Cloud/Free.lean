module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Cloud.External
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Separated.Bound
public import NonzeroQFT.AngularVolume

/-! The exceptional planes for the moving magnetic legs have
zero volume, also for a restricted product. All labels at the
fixed points remain unchanged. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Cloud

open Filter MeasureTheory Real Set
open QFTInfra.Foundation (Point Config)
open scoped Topology ENNReal

open Stress.Fixed.Construction (isOpen_injective_config)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (ae_injective_config)

open Mixed (Symbol Table)
open Stress.Fixed (Observable)
open Critical

variable {m n : ℕ} {δ R M : ℝ} {z : Config 2 m} {f : Point 2 → ℝ}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {t : ℕ → ℝ} {u : Ultrafilter ℕ}
    {X : ℕ → Observable} (A : Table u ν t X) (v : Fin m → Symbol)

def cube (R : ℝ) (n : ℕ) : Set (Config 2 n) :=
  Set.univ.pi fun _ => Metric.closedBall 0 R

theorem volume_restrict (R : ℝ) (n : ℕ) :
    volume.restrict (cube R n) = volumeBox R n :=
  Measure.restrict_pi_pi (fun _ => volume) (fun _ => Metric.closedBall 0 R)

theorem ae_free (R : ℝ) (n : ℕ) : ∀ᵐ x ∂volumeBox R n, Function.Injective x := by
  rw [← volume_restrict]
  exact ae_restrict_of_ae (ae_injective_config _)

def clear (z : Config 2 m) (n : ℕ) : Set (Config 2 n) :=
  {x | Function.Injective (Fin.append z x)}

theorem continuous_join (z : Config 2 m) (n : ℕ) :
    Continuous (fun x : Config 2 n => Fin.append z x) := by
  refine continuous_pi fun i => ?_
  refine Fin.addCases ?_ ?_ i
  · intro j
    simp only [Fin.append_left]
    exact continuous_const
  intro j
  simp only [Fin.append_right]
  exact continuous_apply j

theorem clear_open (z : Config 2 m) (n : ℕ) : IsOpen (clear z n) :=
  (isOpen_injective_config _).preimage (continuous_join z n)

theorem ae_clear (hz : Function.Injective z) (R : ℝ) (n : ℕ) :
    ∀ᵐ x ∂volumeBox R n, x ∈ clear z n := by
  have hp : ∀ᵐ x : Config 2 n ∂volume, ∀ i j, x i ≠ z j := by
    simp only [ae_all_iff]
    exact fun i j => Measure.ae_eval_ne (fun _ : Fin n => (volume : Measure (Point 2))) i (z j)
  rw [← volume_restrict]
  filter_upwards [ae_restrict_of_ae hp, ae_restrict_of_ae (ae_injective_config _)] with x hh hx
  exact Fin.append_injective_iff.mpr ⟨hz, hx, fun i j => Ne.symm (hh j i)⟩

theorem external_continuous (z : Config 2 m) (n : ℕ) :
    ContinuousOn (external A v z) (clear z n) := by
  intro x hx
  exact (((A.read _).analytic hx).continuousAt.comp (continuous_join z n).continuousAt).continuousWithinAt

theorem external_measurable (hz : Function.Injective z) (R : ℝ) (n : ℕ) :
    AEStronglyMeasurable (external A v z) (volumeBox R n) := by
  rw [← Measure.restrict_eq_self_of_ae_mem (ae_clear hz R n)]
  exact (external_continuous A v z n).aestronglyMeasurable (clear_open z n).measurableSet

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Cloud
end
