module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Decay
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Template
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate

open Critical NonGaussian MeasureTheory
open Uniqueness.Rank.Radial.Wall.Read (space)
open Stress.Insertion.Radial (UnitRadius)
open ContinuousLinearMap (adjoint)
open scoped Ring

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {p : RealTest} {Q : FieldLaw 2} {Δ t a b a' b' δ : ℝ}
    [FiniteDimensional ℝ (low Q Δ 21)] {κ : Type} [Fintype κ]
    (e : OrthonormalBasis κ ℝ (low Q Δ 21))

private theorem price (ht : 0 < t) (ht' : t ≤ 1/18) (hδ : δ ≤ t^21) :
    (δ + t^(21 : ℝ))*9 ≤ t^20 := by
  rw [show (21:ℝ) = ↑(21:ℕ) by norm_num,Real.rpow_natCast]
  calc
    _ ≤ (t^21 + t^21)*9 := by gcongr
    _ = t^20 * (18*t) := by ring
    _ ≤ t^20 := mul_le_of_le_one_right (pow_nonneg ht.le _) (by linarith only [ht'])

/-- For the base law, each intermediate mark pays twenty powers. -/
theorem chain (s : Letter.Packet.Field.Radial.System Q Δ) (ht : 0 < t)
    (ht' : t ≤ 1/18) (hδ : δ ≤ t^21)
    {f : low Q Δ 21 →L[ℝ] space Q Δ} {g : space Q Δ →L[ℝ] low Q Δ 21}
    (hf : ‖f‖ ≤ 2) (hg : ‖g‖ ≤ 2)
    (h : ‖g - (low Q Δ 21).orthogonalProjectionOnto‖ ≤ δ)
    (hc : ‖g.comp f - 1‖ ≤ 1/2) (n : ℕ) :
    ‖Renew.marked (step Q Δ t) (Renew.remainder f g (g.comp f)⁻¹ʳ) n‖ ≤ (t^20)^n := by
  have hu : UnitRadius t := ⟨ht,ht'.trans (by norm_num)⟩
  exact Renew.marked_norm_le (step Q Δ t) (Renew.remainder f g (g.comp f)⁻¹ʳ)
    (step_bound s hu) ((one_step s (by norm_num) hu hf hg h hc).trans (price ht ht' hδ)) n

/-- The inner words are selected before the scale and the accuracy.
The outer words may then be chosen at any finer tolerance. -/
theorem prepare (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν S p) (s : Letter.Packet.Field.Radial.System Q Δ)
    (ha : 0 < a) (hab : a < b) (hb : b < 1)
    (ha' : 0 < a') (hab' : a' < b') (hb' : b' < 1) :
    ∃ c : κ → Label a b →₀ ℝ,
      let f := realize e c Q Δ
      (low Q Δ 21).orthogonalProjectionOnto.comp f = 1 ∧ ‖f‖ ≤ 2 ∧
      ∀ δ : ℝ, 0 < δ → δ ≤ 1/8 → ∃ d : κ → Label a' b' →₀ ℝ,
        let g := adjoint (realize e d Q Δ)
        ‖g - (low Q Δ 21).orthogonalProjectionOnto‖ ≤ δ ∧ ‖g‖ ≤ 2 ∧
        ‖g.comp f - 1‖ ≤ 1/4 ∧ IsUnit (g.comp f) ∧ ‖(g.comp f)⁻¹ʳ‖ ≤ 2 ∧
        ∀ t : ℝ, 0 < t → t ≤ 1/18 → δ ≤ t^21 → ∀ n : ℕ,
          ‖Renew.marked (step Q Δ t) (Renew.remainder f g (g.comp f)⁻¹ʳ) n‖ ≤
            (t^20)^n := by
  obtain ⟨c,hc,hf⟩ := rows e (Template.dense_of_cluster hν hS hp hQ s ha hab hb) zero_lt_one
  have hfc := column_bound hf
  refine ⟨c,hc,hfc,fun δ hδ hδ' => ?_⟩
  obtain ⟨d,_,hd⟩ := rows e (Template.dense_of_cluster hν hS hp hQ s ha' hab' hb') hδ
  obtain ⟨he,hg⟩ := dual_bound hd (hδ'.trans (by norm_num))
  have hm := gram hc hfc (he.trans hδ')
  have hm' := hm.trans (by norm_num : (1:ℝ)/4 ≤ 1/2)
  obtain ⟨hu,hi⟩ := invert hm'
  exact ⟨d,he,hg,hm,hu,hi,fun _ ht ht' h => chain s ht ht' h hfc hg he hm'⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate
end
