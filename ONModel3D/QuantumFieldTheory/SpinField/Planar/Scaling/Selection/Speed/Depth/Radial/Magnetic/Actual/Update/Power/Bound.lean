module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Update.Power.Pair
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The two components have opposite variance in their moment
indices. Keep them separate so the same layer bound can be requested
at higher moments before pricing a signed test. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Update.Power

open Finset Reference
open Reverse (Cost)
open Chain.Scale.Report.Gain.Carrier (Decays)
open scoped Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {s K k a K' k' a' : ℕ} {q z : Letters A} {δ D δ' D' : ℝ} {v u : Pair A s}

structure Bound (q z : Letters A) (K k a : ℕ) (δ D : ℝ) (v : Pair A s) : Prop where
  field : Decays q K δ D v.1
  row : Cost z k a D v.2

theorem Bound.nonneg (h : Bound q z K k a δ D v) : 0 ≤ D := h.field.nonneg

theorem Bound.mono (h : Bound q z K k a δ D v) (hK : K' ≤ K) (hk : k ≤ k') (ha : a ≤ a')
    (hδ : δ' ≤ δ) (hD : D ≤ D') : Bound q z K' k' a' δ' D' v :=
  ⟨h.field.mono hK hδ hD,h.row.mono h.nonneg hk ha hD⟩

theorem Bound.scale (h : Bound q z K k a δ D v) (c : ℝ) :
    Bound q z K k a δ (|c| * D) (c • v) := by
  refine ⟨h.field.scale c,⟨?_,fun n hn f => ?_⟩⟩
  · rw [Prod.smul_snd,LinearMap.smul_apply,h.row.zero,smul_zero]
  rw [Prod.smul_snd,LinearMap.smul_apply,smul_eq_mul,abs_mul]
  exact (mul_le_mul_of_nonneg_left (h.row.bound n hn f) (abs_nonneg c)).trans_eq (by ring)

theorem Bound.sum {I : Type} {S : Finset I} {V : I → Pair A s} {B : I → ℝ}
    (h : ∀ i ∈ S, Bound q z K k a δ (B i) (V i)) (hK : 1 ≤ K) :
    Bound q z K k a δ (∑ i ∈ S, B i) (∑ i ∈ S, V i) := by
  refine ⟨?_,⟨?_,fun n hn f => ?_⟩⟩
  · rw [Prod.fst_sum]
    exact Decays.sum (fun i hi => (h i hi).field) hK
  · rw [Prod.snd_sum,LinearMap.sum_apply]
    exact sum_eq_zero fun i hi => (h i hi).row.zero
  rw [Prod.snd_sum,LinearMap.sum_apply,sum_mul,sum_mul]
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i hi => (h i hi).row.bound n hn f)

theorem Bound.add (h : Bound q z K k a δ D v) (h' : Bound q z K k a δ D' u) (hK : 1 ≤ K) :
    Bound q z K k a δ (D+D') (v+u) := by
  let V := fun i : Bool => if i then v else u
  let B := fun i : Bool => if i then D else D'
  have hb (i : Bool) (_ : i ∈ univ) : Bound q z K k a δ (B i) (V i) := by
    cases i
    · exact h'
    · exact h
  simpa only [Fintype.sum_bool] using! Bound.sum hb hK

theorem Bound.sub (h : Bound q z K k a δ D v) (h' : Bound q z K k a δ D' u) (hK : 1 ≤ K) :
    Bound q z K k a δ (D+D') (v-u) := by
  rw [sub_eq_add_neg,← neg_one_smul ℝ u]
  simpa only [abs_neg,abs_one,one_mul] using
    h.add (h'.scale (-1)) hK

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Update.Power
end
