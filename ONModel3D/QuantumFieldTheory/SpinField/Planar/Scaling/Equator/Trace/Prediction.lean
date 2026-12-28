module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Prediction.Correction
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Prediction.Stencil

/-! # Controlling the trace moments by one reflected spin sequence

The hypothesis on the leftover lattice sum concerns only magnetic
contacts, tuples meeting the removed cube and the spatial tail. The
exterior part and the passage to bounded mirror readings are proved
for every compactly supported word. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Prediction

open Critical NonGaussian Filter MeasureTheory
open QFTInfra.LatticeMaximalCorrelation (Normal)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {n : Normal} {q : ℤ}

open Stress.Fixed
open Prediction.Magnetic

variable {S : LatticeFamily} {p : RealTest} {w : Word} {e : Experiment ν}
    {T : ℕ → ℕ → Stencil} {R : ℕ → ℕ → ℕ}

theorem trace (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (hc : ∀ i, HasCompactSupport ⇑(w.test i))
    (ht : ∀ s j, (T s j).toSensor = e.sensor s j)
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ s in atTop,
      ∃ (M : ℕ) (i : Fin 3) (L N : ℕ → ℕ) (A : ℝ), Control e.mirror i L N ∧ 0 ≤ A ∧
        ∀ᶠ j in atTop, DependsOn ((T s j).scalar ν (R s j)) (box (N j) : Set Site) ∧
          prediction ((T s j).scalar ν (R s j)) (N j) ≤
            A * prediction (e.mirror j).trace.value (N j) ∧
          |remainder ν S (T s j) (probeUnit ν S p) (mesh j) w hc (e.contact s j)
            (R s j) (N j) M| ≤ ε) :
    Mirror.Reads e.mirror (e.traceMoment S p w 1 R) := by
  apply reads hν
  intro ε hε
  filter_upwards [h ε hε] with s hs
  obtain ⟨M,i,L,N,A,hX,hA,hj⟩ := hs
  obtain ⟨C,hC,hb⟩ := principal_le hν hS hp vanishing hc M
  refine ⟨i,L,N,C*A,hX,mul_nonneg hC.le hA,?_⟩
  filter_upwards [hb,hj,hX.reach.grows.eventually_gt_atTop 0] with j h₁ h₂ h₃
  unfold Experiment.traceMoment Experiment.vector
  rw [← ht s j,Magnetic.moment_eq hS ν (T s j) (probeUnit ν S p) (mesh j) hc
    (e.contact s j) (R s j) (N j) M,mul_assoc C]
  exact (abs_add_le _ _).trans (add_le_add
    ((h₁ (T s j) (R s j) h₃ h₂.1).trans (mul_le_mul_of_nonneg_left h₂.2.1 hC.le)) h₂.2.2)

theorem trace_of_eq (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (hc : ∀ i, HasCompactSupport ⇑(w.test i))
    (ht : ∀ s j, (T s j).toSensor = e.sensor s j)
    (hm : ∀ s j, (T s j).scalar ν (R s j) = (e.mirror j).trace.value)
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ s in atTop,
      ∃ (M : ℕ) (L N : ℕ → ℕ), Control e.mirror 0 L N ∧
        ∀ᶠ j in atTop, |remainder ν S (T s j) (probeUnit ν S p) (mesh j) w hc
          (e.contact s j) (R s j) (N j) M| ≤ ε) :
    Mirror.Reads e.mirror (e.traceMoment S p w 1 R) := by
  refine trace hν hS hp hc ht fun ε hε => ?_
  filter_upwards [h ε hε] with s hs
  obtain ⟨M,L,N,hX,hj⟩ := hs
  refine ⟨M,0,L,N,1,hX,zero_le_one,?_⟩
  filter_upwards [hX.shrinks 1,hj] with j h₁ h₂
  rw [hm s j,one_mul]
  rw [one_mul] at h₁
  exact ⟨dependsOn_box_mono h₁ (hX.support j),le_rfl,h₂⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Prediction
end
