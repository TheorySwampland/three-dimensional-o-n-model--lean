module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Condition.Actual.Vector
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Embedding.Physical
import Mathlib.Tactic.Linarith

/-! Identify a unit vector from the single coefficient against
its proposed realization. In the continuum limit the denominator
is the norm of the projection onto the zero-time record. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Condition.Actual

open Filter MeasureTheory Critical StatisticalMechanics
open NonGaussian (betaChi)
open Equator.Prior.Volume (Config)
open Equator.Loop.Time.Light
open QFTInfra.Foundation (Point)
open Recovery.Plane (Realization project space)
open Recovery.Plane.Embedding (physical physical_apply pull lattice lattice_limit)
open scoped Topology ComplexInnerProductSpace

variable {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {ν : ProbabilityMeasure Config} {Q : FieldLaw 2} {π : ℕ → Ξ → Config} {G : Ξ → Field 2}
    {S : LatticeFamily} {z : Collision.UnitFn} {a : ℕ → Spacing}
    (r : Realization ρ ν.toMeasure Q π G (fun n => Recovery.Strong.Mesh.field S z (a n)))
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (ha : Vanishing a) (hl : Tendsto (fun n => law ν S z (a n)) atTop (𝓝 Q))
    (hn : Q.toMeasure ≠ Measure.dirac (0 : Field 2))
    {U : Ultrafilter ℕ} (hu : (U : Filter ℕ) ≤ atTop)
    {V : Ultrafilter Index} (hv : (V : Filter Index) ≤ mesh U)

private theorem unit_eq {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    {x y : K} (hx : 0 < ‖x‖) (hy : ‖y‖ = 1) (hi : ⟪x,y⟫ = (‖x‖:ℂ)) :
    y = ((‖x‖⁻¹:ℝ):ℂ) • x := by
  have he : ‖((‖x‖⁻¹:ℝ):ℂ) • x‖ = 1 := by
    rw [norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hx),inv_mul_cancel₀ hx.ne']
  symm
  rw [← sub_eq_zero,← norm_eq_zero,← sq_eq_sq₀ (norm_nonneg _) le_rfl,norm_sub_sq (𝕜 := ℂ),
    he,hy,inner_smul_left,hi,Complex.conj_ofReal,← Complex.ofReal_mul,inv_mul_cancel₀ hx.ne']
  norm_num

theorem realize {H : Point 2 → ℝ} {w : Collision.UnitFn} (hH : HasCompactSupport H)
    (v : Lp ℂ 2 Q.toMeasure) (hp : 0 < ‖project Q v‖)
    (h : Tendsto (fun j => Recovery.Plane.Embedding.pull (r.mesh j) (input w (a j) ν hH)) atTop (𝓝 (Recovery.Plane.Embedding.pull r.field v)))
    (hz : Tendsto (fun j => normalizer w (a j) ν H) atTop (𝓝 ‖project Q v‖)) :
    Ultra.vector V (Quantum.state (fun i => Mesh.sample w (a i) H)) =
      physical r hν hS ha hl hn hu hv (((‖project Q v‖⁻¹ : ℝ) : ℂ) • project Q v) := by
  let x := project Q v
  have h₁ : Tendsto (fun j => ⟪((lattice r x).val j).val,input w (a j) ν hH⟫)
      atTop (𝓝 ⟪x.val,v⟫) := by
    have hi := (lattice_limit r hν hS ha hl hn x).inner (𝕜 := ℂ) h
    rw [LinearIsometry.inner_map_map] at hi
    refine hi.congr fun j => ?_
    exact (Recovery.Plane.Embedding.pull (r.mesh j)).inner_map_map ((lattice r x).val j).val
      (input w (a j) ν hH)
  have h₂ : ⟪x.val,v⟫ = (‖x‖:ℂ)^2 := by
    refine (Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left x v).symm.trans ?_
    exact inner_self_eq_norm_sq_to_K x
  have h₃ : ⟪x.val,v⟫ / (‖x‖:ℂ) = (‖x‖:ℂ) := by
    rw [h₂,sq,mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.mpr hp.ne')]
  have ht := h₁.div (Complex.continuous_ofReal.continuousAt.tendsto.comp hz)
    (Complex.ofReal_ne_zero.mpr hp.ne')
  rw [h₃] at ht
  let J := physical r hν hS ha hl hn hu hv
  have hi : ⟪J x,Ultra.vector V (Quantum.state (fun i => Mesh.sample w (a i) H))⟫ =
      (‖J x‖:ℂ) := by
    rw [J.norm_map]
    unfold J
    rw [physical_apply]
    exact rows w hν hH a hv _ (ht.mono_left hu)
  have hJ : 0 < ‖J x‖ := hp.trans_eq (J.norm_map _).symm
  have he := unit_eq hJ (Quantum.norm_state _ _) hi
  rw [J.norm_map,← map_smul] at he
  exact he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Condition.Actual
