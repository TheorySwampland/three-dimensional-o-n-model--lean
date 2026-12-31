module

public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Compact.Result

/-! The upper norm estimate suffices for the full strong convergence.
Every fixed exterior cylinder tests the original lattice observable
exactly, and these cylinders approximate the putative limit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Unit

open QuantumFieldTheory.SpinField Filter MeasureTheory
open Critical Critical.Interaction Planar.Scaling Planar.Scaling.Thermal
open NonGaussian (betaChi)
open Bond (Observable Magnetic Vector width probe)
open Bond.Single (predicted action action_probe resize)
open Bond.Single.History.Moment (DX)
open Bond.Single.Barrier.Compact (StrongOn)
open Uniqueness (Realizes)
open Uniqueness.Rank.Radial.Wall
open Read (back back_pair resized_cylinder cylinder_probe)
open Read.Word.Variable (Origin original)
open Planar.Recovery.Strong.Magnetic (info)
open scoped Topology InnerProductSpace BoundedContinuousFunction

variable {ν : Bond.State} {S : LatticeFamily} {f : RealTest} {Q : FieldLaw 2}
    {u : ℕ → ℕ} {X : ℕ → Observable} {p : Ultrafilter ℕ} {Δ : ℝ}
    {w : Magnetic Q} {s : Spacing}

def prediction (ν : Bond.State) (a : ℝ) (n : ℕ) (F : Observable) : Vector ν :=
  (DX ν F (width 1 n))⁻¹ • predicted ν (width a n) F

theorem prediction_norm (ν : Bond.State) (a : ℝ) (n : ℕ) (F : Observable) :
    ‖prediction ν a n F‖ = DX ν F (width a n) / DX ν F (width 1 n) := by
  have hn : 0 ≤ DX ν F (width 1 n) := norm_nonneg _
  rw [prediction,norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr hn)]
  exact (div_eq_inv_mul _ _).symm

theorem close (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : Realizes ν S f u Q) (hk : (p : Filter ℕ) ≤ atTop)
    (sc : Scales Q Δ) (hw : Origin ν hS f h.pos p s X w)
    (hub : ∀ δ > (0:ℝ), ∀ᶠ i in p, DX ν (X i) (width s.val (u i)) /
      DX ν (X i) (width 1 (u i)) ≤ ‖back sc s w‖ + δ) :
    StrongOn hS f h.pos p (fun i => prediction ν s.val (u i) (X i))
      (action sc s (back sc s w)) := by
  intro ε he
  have hm : AEStronglyMeasurable[info exterior] (back sc s w) Q.toMeasure :=
    restrict_measurable _ _
  obtain ⟨F,hF,hF'⟩ := approximate hm (half_pos he)
  rw [dist_eq_norm] at hF'
  let Y := resize Δ s F
  have hY := (resized_cylinder hF Δ s).2
  have hy : ‖action sc s (back sc s w) - probe Q Y‖ < ε/2 := by
    unfold Y
    rw [← action_probe sc,← map_sub,LinearIsometry.norm_map]
    exact hF'
  refine ⟨Y,hy.trans (half_lt_self he),?_⟩
  let R := ‖back sc s w‖
  have h₁ : R < Real.sqrt (R^2 + (ε/2)^2) :=
    (Real.lt_sqrt (norm_nonneg _)).mpr (lt_add_of_pos_right _ (sq_pos_of_pos (half_pos he)))
  have h₂ := pow_lt_pow_left₀ hy (norm_nonneg _) (by decide : 2 ≠ 0)
  have hh := (((hw.pair hν hY).const_mul 2).sub
    ((Bond.tendsto_read_sq ν hS f h.limit.1 Y).mono_left hk))
  have hpair : ⟪action sc s (back sc s w),probe Q Y⟫_ℝ = ⟪w,probe Q Y⟫_ℝ := by
    unfold Y
    rw [← action_probe sc,LinearIsometry.inner_map_map,back_pair sc s w (cylinder_probe hF Q)]
  have he' : 2 * ⟪w,probe Q Y⟫_ℝ - ‖probe Q Y‖^2 =
      R^2 - ‖action sc s (back sc s w) - probe Q Y‖^2 := by
    rw [norm_sub_sq_real,hpair,LinearIsometry.norm_map]
    unfold R
    ring
  rw [he'] at hh
  filter_upwards [hub _ (sub_pos.mpr h₁),hh.eventually_const_lt
    (sub_lt_sub_left h₂ (R^2))] with i hi hj
  rw [← prediction_norm] at hi
  change ‖prediction ν s.val (u i) (X i)‖ ≤ R + (_ - R) at hi
  rw [add_sub_cancel] at hi
  have ht := (pow_le_pow_left₀ (norm_nonneg _) hi 2).trans_eq
    (Real.sq_sqrt (by positivity))
  apply lt_of_pow_lt_pow_left₀ 2 he.le
  have ho : ⟪prediction ν s.val (u i) (X i),Bond.read ν hS f (reciprocal (u i) (h.pos i)) Y⟫_ℝ =
      ⟪original ν (u i) (X i),Bond.read ν hS f (reciprocal (u i) (h.pos i)) Y⟫_ℝ := by
    rw [prediction,original,real_inner_smul_left,real_inner_smul_left,
      Bond.Single.Barrier.orthogonal hν hS f (h.pos i) hY]
  rw [norm_sub_sq_real,ho]
  linarith only [ht,hj,sq_pos_of_pos he]

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Unit
end
