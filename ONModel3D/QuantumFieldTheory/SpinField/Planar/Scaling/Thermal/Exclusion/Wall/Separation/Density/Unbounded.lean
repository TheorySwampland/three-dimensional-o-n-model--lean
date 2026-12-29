module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Density.Magnetic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Density.Signal

/-! Weakly invisible readings above the cut disappear against every
strong physical vector below the cut. The upper support may be
unbounded. The dense tests of the magnetic subspace only use bounded
continuous field readings on the lower side of the lattice. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Density

open Filter MeasureTheory StatisticalMechanics Critical Uniqueness
open scoped Topology InnerProductSpace BoundedContinuousFunction
open Selection.Threshold (Fiber)
open Detection.Positive.Cross (Space)
open Detection.Positive.Cross renaming Frame → PhysicalFrame
open Detection.Positive.Transfer (plane)
open Detection.Mixing (PositivePlane Order)
open Stiffness.Markov (upper lower)
open Stress.Fixed.Gap.Report renaming Test → TestBound

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
    {u : ℕ → ℕ} {Q : FieldLaw 2} {ι : Type*} {j : ι → ℕ} {h : Realizes ν S p u Q}
    {P : Fiber} {l : Filter ι} {C : PhysicalFrame P l} {W Z : ι → Reading}
    {V : ι → Space} {Ω y : P.E}

/-- The lower magnetic test span. The approximating cylinder is
chosen once for each target vector and tolerance, before the limit. -/
def MagneticSpan (h : Realizes ν S p u Q) (j : ι → ℕ) (C : PhysicalFrame P l) : Prop :=
  ∀ x ∈ P.magnetic, ∀ ε > (0:ℝ), ∃ (G : Field 2 →ᵇ ℝ) (v : ι → Space),
    ∀ᶠ i in l, let X := fun σ => G (Window.normalized h (j i) σ)
      DependsOn X (lower 2 0) ∧ ⇑(v i) =ᵐ[vacuum] predictOld (plane 0) X ∧
      dist (v i) (C.lift i x) < ε

theorem MagneticSpan.limit (hd : MagneticSpan h j C) (hS : IsRawField S)
    (hw : ∀ i, TestBound (W i) 1) (hs : ∀ᶠ i in l, DependsOn (W i) (upper 2 0))
    (hz : WeakZero h l j W) (hv : ∀ i, ‖V i‖ ≤ 1 ∧ ⇑(V i) =ᵐ[vacuum] W i)
    (hy : y ∈ P.magnetic) :
    Tendsto (fun i => ⟪V i,C.lift i y⟫_ℝ) l (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨G,v,hv'⟩ := hd y hy _ (half_pos hε)
  filter_upwards [hs,hv',(hz G).abs.eventually_lt_const (by rw [abs_zero]; exact half_pos hε)]
    with i hi hi' he
  let X := fun σ => G (Window.normalized h (j i) σ)
  have hX : Continuous X := G.continuous.comp
    ((lattice_scaled hS (probeUnit ν S p)).continuous _)
  have he' : |⟪V i,v i⟫_ℝ| < ε/2 := by
    rw [← angular_pair (hw i) hi hX.measurable
      (hX.integrable_of_hasCompactSupport (.of_compactSpace _)) hi'.1 (hv i).2 hi'.2.1]
    exact he
  rw [Real.dist_eq,sub_zero]
  have ht := abs_sub_le ⟪V i,C.lift i y⟫_ℝ ⟪V i,v i⟫_ℝ 0
  rw [sub_zero,sub_zero] at ht
  refine ht.trans_lt ?_
  rw [← inner_sub_right]
  have hh := (abs_real_inner_le_norm (V i) (C.lift i y - v i)).trans
    (mul_le_of_le_one_left (norm_nonneg _) (hv i).1)
  rw [← dist_eq_norm,dist_comm] at hh
  exact (add_lt_add (hh.trans_lt hi'.2.2) he').trans_eq (add_halves ε)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Density
end
