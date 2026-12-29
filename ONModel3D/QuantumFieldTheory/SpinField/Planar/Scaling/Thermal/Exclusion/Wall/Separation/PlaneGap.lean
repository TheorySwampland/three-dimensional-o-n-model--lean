module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.PlaneWall
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Density.Reflection

/-! The gap between the physical support of a weak test and the
separating plane is fixed in physical units. No bound on the values
of a signed insertion is required uniformly over the meshes. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch

open Filter MeasureTheory Critical Uniqueness
open NonGaussian (betaChi)
open scoped Topology Classical BoundedContinuousFunction
open QFTInfra.Foundation Recovery
open Recovery.Block (Generates)
variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
  {u : ℕ → ℕ} {Q : FieldLaw 2} {ι : Type*} {l : Filter ι} {j : ι → ℕ}
  {h : Realizes ν S p u Q} {D H : ι → Set Site} {W X : ι → Reading}
  {V : Set (Point 2)} {A B C : ℕ → Set Site} {δ : ℝ} {Z : ι → Reading}
open Block.Unit (Moving)
open Stress.Fixed.Gap.Report renaming Test → TestBound


open StatisticalMechanics Stiffness.Markov

variable {q : Fin 3} {k : ℕ → ℤ} {M b : ℝ}

theorem WeakZero.above (hw : WeakZero h l j W)
    (hQ : Q.toMeasure ≠ Measure.dirac (0 : Field 2))
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hj : Tendsto j l atTop)
    (hm : ∀ i, Measurable (W i)) (hb : ∀ i σ, |W i σ| ≤ 1)
    (hd : ∀ᶠ i in l, DependsOn (W i) (location (Window.mesh h (j i)) ⁻¹' V))
    (ha : Block.Unit.Rectangular V) (hu : ∀ x ∈ V, b ≤ x q)
    (hδ : 0 < δ) (hk : ∀ᶠ n in atTop, (Window.mesh h n).val * k n + δ ≤ b)
    (hx : ∀ᶠ i in l, Stress.Fixed.IsBoundedObservable (Z i) ∧
      DependsOn (Z i) (lower q (k (j i))))
    (he : ∀ᶠ i in l, (∫ σ, predictOld (level q (k (j i))) (Z i) σ ^ 2 ∂vacuum) ≤ M) :
    Tendsto (fun i => ∫ σ, Z i σ * W i σ ∂vacuum) l (𝓝 0) := by
  let a := Window.mesh h
  refine hw.plane hQ hν hS hj hm hb hd (ha.moving (vanishing_reciprocal h.strict h.pos))
    ?_ hδ ?_ hx ((hx.and he).mono fun _ hi => ⟨Density.predicted_square hi.1.1 _,hi.2⟩)
  · filter_upwards [hj.eventually hk] with i hi x hxi
    refine (Int.cast_le (R := ℝ)).mp ?_
    apply le_of_mul_le_mul_left _ (a (j i)).property
    exact (le_add_of_nonneg_right hδ.le).trans (hi.trans (hu _ hxi))
  filter_upwards [hk] with n hn x hx y hy
  rw [← Block.Unit.distance]
  have hp := dist_le_pi_dist (location (a n) x) (location (a n) y) q
  rw [Real.dist_eq] at hp
  refine le_trans ?_ ((le_abs_self _).trans hp)
  have hy' : location (a n) y q = (a n).val * ↑(k n) := by
    rw [location,show y q = k n from hy]
  rw [hy']
  exact le_sub_iff_add_le'.mpr (hn.trans (hu _ hx))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch
