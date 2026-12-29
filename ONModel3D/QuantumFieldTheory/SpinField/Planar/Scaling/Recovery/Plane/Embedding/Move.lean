module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Embedding.Relocate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Stationary
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Translate
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Exterior.Joint.Motion
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Exterior.Joint.Integral
import Mathlib.Tactic.Linarith

/-! A lattice translation with a limiting physical displacement gives
another realization. Convergence in measure is checked one test at a time. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Embedding

open Critical Scaling Strong Filter MeasureTheory QFTInfra.Foundation
open StatisticalMechanics (shift)
open NonGaussian (betaChi)
open Selection.Letter.Packet.Field.Annulus (move)
open Thermal.Heated.Exterior.Joint (continuous_transport moving)
open scoped Topology

variable {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]

theorem vary {u v : ℕ → Ξ → ℝ} {X : Ξ → ℝ}
    (hv : TendstoInMeasure ρ v atTop X)
    (hm : ∀ n, Measurable (fun ξ => min 1 (dist (u n ξ) (v n ξ))))
    (h : Tendsto (fun n => ∫ ξ, min 1 (dist (u n ξ) (v n ξ)) ∂ρ) atTop (𝓝 0)) :
    TendstoInMeasure ρ u atTop X := by
  refine tendstoInMeasure_iff_measureReal_dist.mpr fun ε he => ?_
  let d := min 1 (ε / 2)
  have hd : 0 < d := lt_min zero_lt_one (half_pos he)
  have ht := (h.div_const d).add
    (tendstoInMeasure_iff_measureReal_dist.mp hv (ε / 2) (half_pos he))
  rw [zero_div,zero_add] at ht
  refine squeeze_zero (fun _ => measureReal_nonneg) (fun n => ?_) ht
  let e ξ := min 1 (dist (u n ξ) (v n ξ))
  let A := {ξ | d ≤ e ξ}
  let B := {ξ | ε / 2 ≤ dist (v n ξ) (X ξ)}

  have hi : Integrable e ρ := Integrable.of_bound (hm n).aestronglyMeasurable 1
    (.of_forall fun ξ => (Real.norm_of_nonneg
      (le_min zero_le_one dist_nonneg)).trans_le (min_le_left _ _))
  have ha : ρ.real A ≤ (∫ ξ, e ξ ∂ρ) / d := by
    rw [le_div_iff₀' hd]
    exact mul_meas_ge_le_integral_of_nonneg
      (.of_forall fun _ => le_min zero_le_one dist_nonneg) hi d
  refine le_trans (measureReal_mono ?_) ((measureReal_union_le A B).trans (add_le_add ha le_rfl))
  intro ξ hξ
  by_cases hξ' : ε/2 ≤ dist (v n ξ) (X ξ)
  · exact Or.inr hξ'
  change ε ≤ dist (u n ξ) (X ξ) at hξ
  exact Or.inl (min_le_min le_rfl (show ε/2 ≤ dist (u n ξ) (v n ξ) by
    linarith only [hξ,hξ',dist_triangle (u n ξ) (v n ξ) (X ξ)]))

variable {μ : FieldLaw 2} {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {a : ℕ → Spacing} {z : Spacing → Spacing} {π : ℕ → Ξ → SpinConfiguration 2}
    {G : Ξ → Field 2} (r : Realization ρ ν.toMeasure μ π G (fun n => Mesh.field S z (a n)))

include r in
theorem shifting_eval
    (hl : Tendsto (fun n => law ν S z (a n)) atTop (𝓝 μ))
    {v : ℕ → Point 2} {x : Point 2} (hv : Tendsto v atTop (𝓝 x)) (f : SpinTest 2) :
    TendstoInMeasure ρ (fun n ξ => move (v n) (Mesh.field S z (a n) (π n ξ)) f)
      atTop (fun ξ => move x (G ξ) f) := by
  let e (y : Point 2) (ω : Field 2) := min 1 (dist (move y ω f) (move x ω f))

  have hc : Continuous (fun p : Field 2 × Point 2 => e p.2 p.1) :=
    continuous_const.min (((continuous_eval_const f).comp
      (continuous_transport.comp continuous_swap)).dist
      ((continuous_eval_const f).comp
        (continuous_transport.comp (continuous_const.prodMk continuous_fst))))
  have hm (y : Point 2) : Measurable (e y) :=
    (hc.comp (continuous_id.prodMk (continuous_const (y := y)))).measurable
  have he (y : Point 2) (ω : Field 2) : ‖e y ω‖ ≤ 1 :=
    (Real.norm_of_nonneg (le_min zero_le_one dist_nonneg)).trans_le (min_le_left _ _)
  have ht := moving hl hv (F := e) hc he
  have hz : (∫ ω, e x ω ∂μ.toMeasure) = 0 := by simp [e]
  rw [hz] at ht
  refine vary (v := fun n ξ => move x (Mesh.field S z (a n) (π n ξ)) f)
    (r.limit (f.compSubConstCLM ℝ x)) (fun n =>
      (hm (v n)).comp ((r.measurable n).comp (r.mesh n).measurable)) ?_
  refine ht.congr fun n => ?_
  have hmap : ρ.map (Mesh.field S z (a n) ∘ π n) = (law ν S z (a n)).toMeasure := by
    rw [← Measure.map_map (r.measurable n) (r.mesh n).measurable,(r.mesh n).map_eq]
    rfl
  rw [← hmap,integral_map ((r.measurable n).comp (r.mesh n).measurable).aemeasurable
    (hm (v n)).aestronglyMeasurable]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Embedding
end
