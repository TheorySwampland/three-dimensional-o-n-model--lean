module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Prediction.Strip.Estimate

/-! # Reading the solenoidal strip using a single local scalar

The full transverse sum is measured with the inverse-mesh
multiple of a one-step observable. Its contact error is kept in the
one-step enlargement of the sensor, without a separate large-distance
tail. The stencil and the observation window may depend on the cutoff. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Prediction

open Critical NonGaussian Filter MeasureTheory
open QFTInfra.LatticeMaximalCorrelation (Normal)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {n : Normal} {q : ℤ}

open Stress.Fixed
open Prediction.Magnetic
open Difference (step thicken)

namespace Strip

variable {S : LatticeFamily} {z : Spacing → Spacing} {p : RealTest}
    {w : Word} {b : Spacing} {e : Experiment ν}

variable {T : ℕ → ℕ → Stencil}

theorem reads (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (hc : ∀ i, HasCompactSupport ⇑(w.test i))
    (ht : ∀ s j, (T s j).toSensor = e.sensor s j)
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ s in atTop,
      ∃ (M : ℕ) (i : Fin 3) (L N : ℕ → ℕ) (A : ℝ), Control e.mirror i L N ∧ 0 ≤ A ∧
        ∀ᶠ j in atTop, Within (T s j) j M ∧
          DependsOn (source ν (T s j) j) (box (N j) : Set Site) ∧
          prediction (source ν (T s j) j) (N j) ≤
            A * prediction (e.mirror j).trace.value (N j) ∧
          |residue ν S (T s j) (probeUnit ν S p) (mesh j) w hc (e.contact s j) (N j)| ≤ ε) :
    Mirror.Reads e.mirror (Solenoidal.reading e S p w) := by
  refine Prediction.reads hν fun ε hε => ?_
  filter_upwards [h ε hε] with s hs
  obtain ⟨M,i,L,N,A,hX,hA,hj⟩ := hs
  obtain ⟨C,hC,hb⟩ := principal_le hν hS hp hc M
  refine ⟨i,L,N,C*A,hX,mul_nonneg hC.le hA,?_⟩
  filter_upwards [hb,hj,hX.reach.grows.eventually_gt_atTop 0] with j h₁ h₂ h₃
  dsimp only [Solenoidal.reading,Solenoidal.region,Experiment.vector]
  rw [← ht s j,mul_assoc C]
  have hs := Strip.split hS ν (T s j) (probeUnit ν S p) (mesh j) hc (e.contact s j) (N j)
  exact (congrArg (fun x : ℝ => |x|) hs).le.trans ((abs_add_le _ _).trans
    (add_le_add ((h₁ h₂.1 h₃ h₂.2.1).trans (mul_le_mul_of_nonneg_left h₂.2.2.1 hC.le))
      h₂.2.2.2))

theorem reads_of_eq (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (hc : ∀ i, HasCompactSupport ⇑(w.test i))
    (ht : ∀ s j, (T s j).toSensor = e.sensor s j)
    (hm : ∀ s j, source ν (T s j) j = (e.mirror j).trace.value)
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ s in atTop,
      ∃ (M : ℕ) (L N : ℕ → ℕ), Control e.mirror 0 L N ∧
        ∀ᶠ j in atTop, Within (T s j) j M ∧
          |residue ν S (T s j) (probeUnit ν S p) (mesh j) w hc (e.contact s j) (N j)| ≤ ε) :
    Mirror.Reads e.mirror (Solenoidal.reading e S p w) := by
  refine reads hν hS hp hc ht fun ε hε => ?_
  filter_upwards [h ε hε] with s hs
  obtain ⟨M,L,N,hX,hj⟩ := hs
  refine ⟨M,0,L,N,1,hX,zero_le_one,?_⟩
  filter_upwards [hX.shrinks 1,hj] with j h₁ h₂
  rw [hm s j,one_mul]
  rw [one_mul] at h₁
  exact ⟨h₂.1,dependsOn_box_mono h₁ (hX.support j),le_rfl,h₂.2⟩

theorem checks (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (hc : ∀ i, HasCompactSupport ⇑(w.test i))
    (ht : ∀ s j, (T s j).toSensor = e.sensor s j)
    (hm : ∀ s j, source ν (T s j) j = (e.mirror j).trace.value)
    (hi : ∀ᶠ s in atTop, ∀ᶠ j in atTop, Source.Encloses (mesh j) w (e.sensor s j))
    (hs : Tendsto (Function.uncurry (Solenoidal.slideWork e S p w)) (atTop.curry atTop) (𝓝 0))
    (ha : Tendsto (Function.uncurry (Solenoidal.stretchWork e S p w)) (atTop.curry atTop) (𝓝 0))
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ s in atTop,
      ∃ (M : ℕ) (L N : ℕ → ℕ), Control e.mirror 0 L N ∧
        ∀ᶠ j in atTop, Within (T s j) j M ∧
          |residue ν S (T s j) (probeUnit ν S p) (mesh j) w hc (e.contact s j) (N j)| ≤ ε) :
    e.Checks S p w :=
  Solenoidal.checks hS hi hs ha (reads_of_eq hν hS hp hc ht hm h)

end Strip

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Prediction
end
