module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Report.White.Price.Middle
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Report.White.Price.Strips
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Report.White.Price.Reflection

/-!
# A uniform positive excess moment at every fixed signal strength

Split into alternating strips. The two sparse experiments double the
precision of their retained sites. Repeated reflection bounds their
likelihoods by duality. Along the sine and cosine amplitude path, the
precision slope is increasing by positivity of the covariance and its
entrywise square. Thus the moment at equal strengths is at most the
larger endpoint moment.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Displacement.Report

open Critical NonGaussian MeasureTheory
open QFTInfra.LatticeMaximalCorrelation (IsLocalL2 shift incr shift_zero shift_sub shift_shift)
open Shell (mirror mirror_nonneg)
open Displacement.Odd

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {X Y : Observable} {r s : ℕ}

namespace White

open Filter Matrix
open Gaussian (Table Frame)

namespace Price

def experiment (ν : ProbabilityMeasure (SpinConfiguration 2)) (T : ℝ) (r : ℕ)
    (X : Finset Site) : Experiment (SpinConfiguration 2) (Index r) where
  prior := ν
  signal := White.signal ν T r
  selector i := decide (i.1.val ∈ X)
  continuous := continuous_signal _ _ _

theorem drive_start (ν : ProbabilityMeasure (SpinConfiguration 2)) (T : ℝ)
    (r : ℕ) (X : Finset Site) :
    (experiment ν T r X).drive 0 = panel ν T r (band r \ X) := by
  funext σ i
  change amplitude (fun j : Index r => decide (j.1.val ∈ X)) 0 i * signal ν T r σ i = _
  rw [start]
  by_cases h : i.1.val ∈ X
  · simp [panel,h]
  · simp [panel,h,i.1.property]

theorem drive_end (ν : ProbabilityMeasure (SpinConfiguration 2)) (T : ℝ)
    (r : ℕ) (X : Finset Site) :
    (experiment ν T r X).drive (Real.pi/2) = panel ν T r X := by
  funext σ i
  change amplitude (fun j : Index r => decide (j.1.val ∈ X)) (Real.pi/2) i *
    signal ν T r σ i = _
  rw [endpoint]
  simp [panel,ite_mul]

theorem moment_of_control (hν : IsFreeBoundaryState betaChi ν) {T : ℝ}
    (h : Reflection.Control ν T) :
    ∃ p C : ℝ, 0 < p ∧ 1 ≤ C ∧ ∀ᶠ r : ℕ in atTop,
      Gaussian.Moment ν.toMeasure (signal ν T r) p C := by
  obtain ⟨n,C,hn,hC,hstrip⟩ := strips hν h
  refine ⟨excess n,C+1,excess_pos hn,le_add_of_nonneg_left hC,?_⟩
  filter_upwards [hstrip] with r hr
  obtain ⟨X,_,h₁,h₀⟩ := hr
  refine (experiment ν T r X).moment hn hC ?_ ?_
  · rw [drive_start]
    exact h₀
  · rw [drive_end]
    exact h₁

end Price

theorem price (hν : IsFreeBoundaryState betaChi ν)
    {η L : ℝ} (hη : 0 < η) (hL : 0 < L)
    (hg : ∀ N, Charge.Regular (boxSum ν) (3/2+η) L N) : Price ν :=
  fun T hT => Price.moment_of_control hν (Price.Reflection.control hν hη hL hg T hT)

end White

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Displacement.Report
end
