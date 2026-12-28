module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Sample

/-! Annular magnetic tests probe one original heat bond at a time.
The normalized mixed reading equals the corresponding inner product
against the unit wall direction, with no resampling of the other leg. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond

open Critical MeasureTheory StatisticalMechanics
open NonGaussian (betaChi)
open scoped InnerProductSpace

def width (a : ℝ) (n : ℕ) := a * n / 4

def index (a : ℝ) (n : ℕ) := ⌊a * (n : ℝ)⌋₊

variable (ν : State) {S : LatticeFamily} (hS : IsRawField S) (f : RealTest)

def near (a : ℝ) (n : ℕ) : Vector ν := direction ν (width a n) 0

def far (a : ℝ) (n : ℕ) : Vector ν := direction ν (width a n) (endSite (index a n))

/-- The numerator uses a single centered lattice bond. It does not
contain the transverse heat covariance or its scaling exponent. -/
def mixed (n : ℕ) (hn : 0 < n) (a : ℝ) (z : Site) (F : Test) : ℝ :=
  (∫ σ, Unit.U ν z σ * sample ν hS f (reciprocal n hn) F σ ∂ν.toMeasure) / D ν (width a n)

variable {ν hS f} {a b : ℝ} {n : ℕ} {F : Test}

theorem inner_read_eq (hν : IsFreeBoundaryState betaChi ν) (hn : 0 < n) (z : Site)
    (h : ∀ σ η, sample ν hS f (reciprocal n hn) F
        (fillRegion (move z (ball (width a n))) σ η) = sample ν hS f (reciprocal n hn) F σ) :
    ⟪direction ν (width a n) z, read ν hS f (reciprocal n hn) F⟫_ℝ =
      mixed ν hS f n hn a z F := by
  rw [direction, real_inner_smul_left, real_inner_comm, P, read, ContinuousMap.inner_toLp,
    mixed, exterior_pair hν _ _ _ h, inv_mul_eq_div]
  simp only [starRingEnd_apply, star_trivial, wall_apply]

theorem near_read (hν : IsFreeBoundaryState betaChi ν) (hn : 0 < n)
    (hab : a ≤ b) (hF : Annular b F) :
    ⟪near ν a n, read ν hS f (reciprocal n hn) F⟫_ℝ = mixed ν hS f n hn a 0 F := by
  refine inner_read_eq hν hn _ ?_
  rw [move_zero]
  exact sample_near ν hS f hn hF hab

theorem far_read (hν : IsFreeBoundaryState betaChi ν) (hn : 0 < n)
    (ha : 4 < a * n) (hF : Annular a F) :
    ⟪far ν a n, read ν hS f (reciprocal n hn) F⟫_ℝ =
      mixed ν hS f n hn a (endSite (index a n)) F :=
  inner_read_eq hν hn _ (sample_far ν hS f hn hF ha)

theorem near_far (hν : IsFreeBoundaryState betaChi ν) (ha : 8 < a * n) :
    ⟪near ν a n, far ν a n⟫_ℝ =
      (Unit.p ν (index a n) / D ν (width a n))^2 := by
  apply direction_pair hν
  · unfold width
    linarith only [ha]
  · unfold width index
    linarith only [ha, Nat.lt_floor_add_one (a * n)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond
end
