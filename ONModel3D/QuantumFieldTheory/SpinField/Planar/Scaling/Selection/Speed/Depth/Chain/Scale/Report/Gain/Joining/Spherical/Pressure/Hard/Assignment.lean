module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Hard.Order
import Mathlib.Tactic.Positivity

/-! The sum over noncontact ordered assignments is exactly a factorial
multiple of the sum over allowed unordered supports. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Hard

open Finset Reference
open Pressure.Geometry
open Atlas (Cell)
open Grid.Reading (isolate)
open scoped Classical

variable {I : Type} [Fintype I] [DecidableEq I] {n m : ℕ}

variable {A : ℝ}

theorem separated_iff (ha : 0 ≤ A) (s : Finset (Cell m)) (e : Fin n ≃ ↥s) :
    Separated A (fun i => (e i).val) ↔ (contact m A ha).Allowed s := by
  constructor
  · intro h i hi j hj hij
    let u := e.symm ⟨i,hi⟩
    let v := e.symm ⟨j,hj⟩
    have hu : (e u).val = i := congrArg Subtype.val (e.apply_symm_apply _)
    have hv : (e v).val = j := congrArg Subtype.val (e.apply_symm_apply _)
    by_contra hn
    have he : u ≠ v := fun he => hn (hu.symm.trans ((congrArg (fun x => (e x).val) he).trans hv))
    have hh : A/m < dist (e u).val.center (e v).val.center := h he
    rw [hu,hv] at hh
    exact hh.not_ge hij
  intro h i j hij
  exact lt_of_not_ge fun he => hij (e.injective (Subtype.ext
    (h (e i).val (e i).property (e j).val (e j).property he)))

variable {R : Type} [CommRing R] [Algebra ℝ R] (ha : 0 ≤ A) (φ : R →ₗ[ℝ] ℝ)
    (v : Cell m → R)

def assignment (A : ℝ) (φ : R →ₗ[ℝ] ℝ) (v : Cell m → R) (e : Fin n → Cell m) :=
  if Separated A e then φ (∏ i, v (e i)) else 0

include ha in
theorem ordered (n : ℕ) :
    (n.factorial:ℝ)⁻¹ * (∑ e : Fin n → Cell m, assignment A φ v e) =
      ∑ s ∈ univ.powersetCard n, φ (isolate (contact m A ha) v s) := by
  have hf : (n.factorial:ℝ) ≠ 0 := by positivity
  apply (mul_right_inj' hf).mp
  rw [mul_inv_cancel_left₀ hf]
  symm
  refine arrange _ _ (fun x hx => ite_eq_right fun he => hx (Separated.injective he ha)) ?_
  intro s _ e
  rw [assignment,isolate,separated_iff ha]
  split
  · exact congrArg φ ((Fintype.prod_equiv e _ (fun i => v i.val) (fun _ => rfl)).trans
      (Finset.prod_coe_sort s v))
  exact (map_zero φ).symm

theorem series_of_orders :
    (∑' n : ℕ, (n.factorial:ℝ)⁻¹ * (∑ e : Fin n → Cell m, assignment A φ v e)) =
      ∑ s ∈ univ.powerset, φ (isolate (contact m A ha) v s) := by
  rw [sum_powerset]
  simp_rw [ordered ha φ v]
  refine tsum_eq_sum fun n hn => ?_
  have ht : (univ : Finset (Cell m)).card < n := by
    rw [mem_range] at hn
    omega
  rw [powersetCard_eq_empty.mpr ht,sum_empty]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Hard
end
