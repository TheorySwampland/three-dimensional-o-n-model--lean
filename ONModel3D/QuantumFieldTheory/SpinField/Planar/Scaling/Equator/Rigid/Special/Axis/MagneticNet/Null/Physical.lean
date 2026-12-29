module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet.Null.Rescale
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin.Algebra.Lift.Grid
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Ultra.Representative

/-! The lattice tubes give the physical matrix coefficients first
inside every narrower cone, then on the open Euclidean cone itself.
The same vacuum-grid ultrafilter is used for the moving integer sites. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet.Null

open Filter MeasureTheory StatisticalMechanics
open NonGaussian (betaChi)
open Equator.Loop.Time
open Light.Plane (Hilbert nested_le family time toWhole)
open Light.Ultra (sections vector vector_surjective norm_vector)
open Recovery.Plane.Cone.Physical (shift)
open Recovery.Plane.Cone.Ray (count_limit)
open scoped Topology InnerProductSpace

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {U : Ultrafilter ℕ}
    {W : Ultrafilter (ℕ × ℕ)} {t : ℕ → ℝ} {s p η : ℝ}

private theorem node_limit (ht : Tendsto t U atTop) (hs : 0 < s) (a : ℝ) :
    Tendsto (fun n => meshPoint (Real.exp (t n)) (node t s a n)) U
      (𝓝 ((s:ℂ),(a:ℂ),(0:ℂ))) := by
  have h (i : Fin 3) := (Complex.continuous_ofReal.tendsto _).comp (node_rescale ht hs a i)
  have hz : Tendsto (fun n => (((node t s a n 1:ℝ) / Real.exp (t n):ℝ):ℂ))
      U (𝓝 ((0:ℝ):ℂ)) := h 1
  rw [Complex.ofReal_zero] at hz
  exact (h 0).prodMk_nhds ((h 2).prodMk_nhds hz)

private theorem decay (ht : Tendsto t U atTop) (hs : 0 < s) (a : ℝ) (he : 0 < η) :
    Tendsto (fun n => Real.exp (-(node t s a n 0:ℝ)*η)) U (𝓝 0) := by
  have hh : Tendsto (fun n => (node t s a n 0:ℝ)) U atTop :=
    tendsto_intCast_atTop_atTop.comp (node_time_tendsto ht hs a)
  simpa only [neg_mul,Function.comp_def] using
    Real.tendsto_exp_neg_atTop_nhds_zero.comp (hh.atTop_mul_const he)

theorem real_point (p : ℝ) (hs : 0 < s) (a : ℝ) : ((s:ℂ),(a:ℂ),0) ∈ tube p := by
  simpa [tube] using hs

variable (hν : IsFreeBoundaryState betaChi ν)
    (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop) (ht : Tendsto t U atTop)

private theorem narrow (x y : Hilbert hν (nested_le U hW) ht) (hp : 1 < p) :
    ∃ f : Triple → ℂ, DifferentiableOn ℂ f (tube p) ∧
      (∀ z ∈ tube p, ‖f z‖ ≤ ‖x‖*‖y‖) ∧ ∀ s > (0:ℝ), ∀ a : ℝ,
      f ((s:ℂ),(a:ℂ),0) = ⟪x,shift hν hW ht ((a:ℂ)*Complex.I)
        (time hν (nested_le U hW) ht ((s:ℂ)*Complex.I) y)⟫_ℂ := by
  have hsurj := vector_surjective (E := family ν) U (count_limit ht zero_lt_one)
  obtain ⟨X,hX⟩ := hsurj (toWhole hν hW ht x)
  obtain ⟨Y,hY⟩ := hsurj (toWhole hν hW ht y)
  obtain ⟨d,hd,h⟩ := Lower.Corner.full hν hp
  choose F hF hb he using fun n =>
    rescale_full hν h (Real.exp_pos (t n)) (X.val n) (Y.val n)
  have hn := (norm_vector U X).mul (norm_vector U Y)
  rw [hX,hY,LinearIsometry.norm_map,LinearIsometry.norm_map] at hn
  obtain ⟨f,hf,hb',hl⟩ := tube_limit (p := fun _ => p) tendsto_const_nhds hn hF hb
  refine ⟨f,hf,hb',?_⟩
  intro s hs a
  have hm := hl _ (real_point p hs a) _ (node_limit ht hs a)
  have hv := node_pair_limit hν hW ht X Y x y hX hY hs a
  have h₀ := hn.mul (decay ht hs a hd)
  rw [mul_zero] at h₀
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  exact le_antisymm (le_of_tendsto_of_tendsto (hm.sub hv).norm h₀
    (.of_forall fun n => he n _ (node_time_nonneg t s a n))) (norm_nonneg _)

theorem physical_tube (x y : Hilbert hν (nested_le U hW) ht) :
    ∃ f : Triple → ℂ, DifferentiableOn ℂ f (tube 1) ∧
      (∀ z ∈ tube 1, ‖f z‖ ≤ ‖x‖*‖y‖) ∧ ∀ s > (0:ℝ), ∀ a : ℝ,
      f ((s:ℂ),(a:ℂ),0) = ⟪x,shift hν hW ht ((a:ℂ)*Complex.I)
        (time hν (nested_le U hW) ht ((s:ℂ)*Complex.I) y)⟫_ℂ := by
  let b (n : ℕ) := 1 + Real.exp (-(t n))
  have hp (n) : 1 < b n := lt_add_of_pos_right _ (Real.exp_pos _)
  have hu : Tendsto b U (𝓝 1) := by
    simpa only [b,Function.comp_def,add_zero] using
      (Real.tendsto_exp_neg_atTop_nhds_zero.comp ht).const_add 1
  choose F hF hb he using fun n => narrow hν hW ht x y (hp n)
  obtain ⟨f,hf,hb',hl⟩ := tube_limit hu (B := fun _ => ‖x‖*‖y‖) tendsto_const_nhds hF hb
  refine ⟨f,hf,hb',?_⟩
  intro s hs a
  exact tendsto_nhds_unique (hl _ (real_point 1 hs a) _ tendsto_const_nhds)
    (tendsto_const_nhds.congr fun i => (he i s hs a).symm)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet.Null
