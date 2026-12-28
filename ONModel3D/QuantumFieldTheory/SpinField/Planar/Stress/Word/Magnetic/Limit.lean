module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Word.Magnetic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Definition.ConformalFieldTheory
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Word.Magnetic.Continuity
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Word.Magnetic.Average
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Kernel.Read
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Split.Radial.Bump
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Ratio.Limit
import ONModel3D.QuantumFieldTheory.SpinField.Critical.Probe

/-!
# Separated magnetic readings on every vanishing mesh

At the prescribed physical centers first choose a neighborhood where all
lattice representatives agree up to the desired error. Then fix unit bumps
there and use the given mixed-moment limit. Shrinking the bumps identifies
the answer with the original separated kernel.
-/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction

open Critical Critical.Interaction Scaling Filter MeasureTheory QFTInfra.Foundation
open NonGaussian (betaChi)
open QFTInfra.Field.CorrelationFunction
open ConstructiveQFT.Model.Ising3D.ScalingLimit (IsUnitBumpAt)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {μ : FieldLaw 2} {z : Spacing → Spacing} {M : MomentFamily 2} {K : Kernel 2}
    {W : JointDistribution 2 (Fin 2)} {Δ : ℝ}

private theorem close_window (hS : IsRawField S) (h : HasFieldLimit atBot (law ν S z) μ)
    {a : ℕ → Spacing} (ha : Vanishing a) {n : ℕ} (l : Fin n → Fin 2)
    {y : Config 2 n} {δ ε : ℝ} {f : Fin n → RealTest}
    (hf : ∀ i, IsUnitBumpAt (f i) (y i) δ)
    (hε : 0 < ε) (c : ℕ → ℝ)
    (hu : ∀ᶠ k in atTop, ∀ u : Fin n → Site, (∀ i, dist (position (a k) (u i)) (y i) ≤ δ) →
      |(z (a k)).val ^ n * spinMoment ν l u - c k| ≤ ε / 2) :
    ∀ᶠ k in atTop, dist (c k) (FirstZero.Ball.RealWord μ l f) < ε := by
  let m (k : ℕ) := ∏ i, gridMass (a k) (f i)
  let F (k : ℕ) := FirstZero.Ball.RealWord (law ν S z (a k)) l f / m k
  have hm : Tendsto m atTop (𝓝 1) := Magnetic.mass_limit ha hf
  have hw := (h.2 n (fun i => componentTest (l i) (f i))).2.2.comp
    (NonGaussian.Ratio.tendsto_atBot_of_vanishing ha)
  have ht : Tendsto F atTop (𝓝 (FirstZero.Ball.RealWord μ l f)) := by
    simpa only [div_one] using! hw.div hm one_ne_zero
  filter_upwards [hu, hm.eventually_const_lt zero_lt_one,
    Metric.tendsto_nhds.mp ht _ (half_pos hε)] with k hk hp hd
  have hc : dist (c k) (F k) ≤ ε / 2 := by
    rw [dist_comm, Real.dist_eq, div_sub' hp.ne', mul_comm (m k), abs_div, abs_of_pos hp]
    exact (div_le_iff₀ hp).mpr (Magnetic.average ν hS z (a k) l hf hk)
  exact (dist_triangle _ (F k) _).trans_lt
    ((add_lt_add_of_le_of_lt hc hd).trans_eq (add_halves ε))

/-- The original full field limit and separated moment representation suffice.
No stress tensor or matching statement is required. -/
theorem spinKernelLimit_of_fieldLimit
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hf : HasFullLimit ν S)
    (h : HasFieldLimit atBot (law ν S z) μ) (hm : RepresentsMoments μ M)
    (hk : RepresentsSeparated M K) (n : ℕ) : HasSpinKernelLimit ν z K n := by
  intro l y hi a ha x hx
  let F := fun j i => Collision.Split.bump (y i) j
  have hb : ∀ j i, IsUnitBumpAt (F j i) (y i) (Rotation.radius j) :=
    fun j i => Collision.Split.bump_at _ _
  have hp := FirstZero.Ball.word_limit hm hk l hi Rotation.radius_tendsto hb
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨δ, hδ, hu⟩ := Magnetic.near hν hS hf h l hi ha hx (half_pos (half_pos hε))
  obtain ⟨j, hj, hj'⟩ := ((Rotation.radius_tendsto.eventually_le_const hδ).and
    (Metric.tendsto_nhds.mp hp _ (half_pos hε))).exists
  have hc := close_window hS h ha l (fun i => (hb j i).mono hj) (half_pos hε)
    (fun k => (z (a k)).val ^ n * spinMoment ν l (x k)) hu
  filter_upwards [hc] with k hd
  exact (dist_triangle _ (FirstZero.Ball.RealWord μ l (F j)) _).trans_lt
    ((add_lt_add hd hj').trans_eq (add_halves ε))

/-- Every arity and every choice of real labels read the same given kernel
on any sequence of distinct limiting centers. -/
theorem spinKernelLimit_of_conformal
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (n : ℕ) :
    HasSpinKernelLimit ν z K n :=
  spinKernelLimit_of_fieldLimit hν hS (h.has_full_limit plateau plateau_ne_zero) h.convergence
    h.reconstruction.1 h.separated n

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction
end
