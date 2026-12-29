module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Outer.Limit
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.AEMeasurable

/-! An open magnetic annulus defines a closed subspace of the actual square-integrable field observables. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Collar

open Critical Critical.Interaction Filter MeasureTheory
open NonGaussian (betaChi)
open NonGaussian.Pairing (integrableWords_of_limit)
open Collision (HasProducts)
open QFTInfra.Foundation (Point)
open scoped InnerProductSpace Topology BoundedContinuousFunction

variable {ν : State} {S : LatticeFamily} {f : RealTest} {Q : FieldLaw 2}
    {hS : IsRawField S} {u : ℕ → ℕ} {hu : ∀ i, 0 < u i} {a ε : ℝ}

variable {r B b Δ : ℝ} {v w : Magnetic Q} {F : Test}

open Planar.Recovery.Strong.Magnetic (info info_le record evaluate Window)

def subspace (Q : FieldLaw 2) (a : ℝ) := lpMeas ℝ ℝ (info (shell a)) 2 Q.toMeasure

theorem mem : v ∈ subspace Q a ↔ Germ a v := by
  rw [subspace,mem_lpMeas_iff_aestronglyMeasurable]
  constructor
  · intro h
    have hm := (Lp.memLp v).ae_eq h.ae_eq_mk
    refine ⟨_,h.stronglyMeasurable_mk.measurable,hm,?_⟩
    exact Lp.ext (hm.coeFn_toLp.trans h.ae_eq_mk.symm)
  rintro ⟨X,hX,hf,rfl⟩
  exact hX.stronglyMeasurable.aestronglyMeasurable.congr hf.coeFn_toLp.symm

theorem closed (Q : FieldLaw 2) (a : ℝ) : IsClosed (subspace Q a : Set (Magnetic Q)) :=
  isClosed_aestronglyMeasurable (F := ℝ) (p := 2) (μ := Q.toMeasure) (info_le _)

instance (Q : FieldLaw 2) (a : ℝ) : CompleteSpace (subspace Q a) :=
  (closed Q a).completeSpace_coe

def project (a : ℝ) (v : Magnetic Q) := (subspace Q a).starProjection v

theorem germ (a : ℝ) (v : Magnetic Q) : Germ a (project a v) :=
  mem.mp ((subspace Q a).starProjection_apply_mem v)

theorem inner (hw : Germ a w) : ⟪project a v,w⟫_ℝ = ⟪v,w⟫_ℝ := by
  have h := Submodule.inner_left_of_mem_orthogonal (mem.mpr hw)
    ((subspace Q a).sub_starProjection_mem_orthogonal v)
  rw [inner_sub_left] at h
  exact (sub_eq_zero.mp h).symm

theorem score (hw : Germ a w) : 2*⟪v,w⟫_ℝ - ‖w‖^2 ≤ ‖project a v‖^2 := by
  have h := sq_nonneg ‖project a v - w‖
  rw [norm_sub_sq_real,inner hw] at h
  linarith only [h]

theorem identifies (h : ‖Outer.predict (a/4) v‖^2 ≤ ‖project a v‖^2) :
    Outer.predict (a/4) v = project a v := by
  have h' : ‖Outer.predict (a/4) v - project a v‖^2 ≤ 0 := by
    rw [norm_sub_sq_real,Outer.inner (Outer.germ (germ a v) le_rfl),
      ← inner (germ a v),real_inner_self_eq_norm_sq]
    linarith only [h]
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm h' (sq_nonneg _))))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Collar
end
