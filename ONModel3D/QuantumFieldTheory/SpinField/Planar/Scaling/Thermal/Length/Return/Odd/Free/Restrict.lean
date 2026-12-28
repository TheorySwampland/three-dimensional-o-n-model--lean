module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Odd.Free.Graph
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Free.Restrict
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Arrival.Window

/-! Domination of the horizontal response on a restricted
active row. The original scale and separation inequalities
therefore apply to every finite schedule. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Odd

namespace Free
open Collision Collision.Replica Collision.Replica.Free

open NonGaussian Bridge

variable {ν : State} {v w : Dose} {a b : Site → ℝ} {L u c : ℝ} {S : Site → Site → Prop}

theorem response_le_edge (hν : Active ν) {Λ : Finset Site} (i j : ↥Λ) :
    response (graphOf hν Λ) 1 i j ≤ edge ν i.val j.val := by
  rw [response_comm]
  have hh := Arrival.response_le (positive hν).le (q := 1) le_rfl j i
  rw [← state_eq hν] at hh
  exact hh

theorem row.restrict (h : Collision.Replica.Free.row ν v a c) (hν : Active ν)
    (hv : 0 ≤ v) (ha : 0 ≤ a) (Λ : Finset Site) :
    Chain.Row (graphOf hν Λ) (field Λ v) (a ∘ Subtype.val) c := by
  intro i
  calc
    _ ≤ ∑ j : ↥Λ, field Λ v j * (edge ν i.val j.val * a j.val) := by
      refine Finset.sum_le_sum fun j _ => ?_
      rw [mul_left_comm, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (response_le_edge hν i j) (hv j.val)) (ha j.val)
    _ ≤ ∑ j ∈ v.support, v j * (edge ν i.val j * a j) :=
      sum_field_le hv (f := fun j => edge ν i.val j * a j)
        (fun j => mul_nonneg (hν.twoPoint_nonneg _) (ha j)) Λ
    _ ≤ _ := by simpa only [mul_assoc, mul_left_comm, Function.comp_apply] using h i.val

theorem Scale.restrict (hs : Scale ν v a b) (hν : Active ν)
    (hv : 0 ≤ v) (Λ : Finset Site) :
    Chain.Scale (graphOf hν Λ) (field Λ v) (a ∘ Subtype.val) (b ∘ Subtype.val) where
  ha i := hs.ha i.val
  hb i := hs.hb i.val
  plus := row.restrict hs.plus hν hv (fun i => (hs.ha i).le) Λ
  minus := row.restrict hs.minus hν hv (fun i => (hs.hb i).le) Λ

theorem Cost.restrict (hc : Cost ν v a b c) (hν : Active ν)
    (hv : 0 ≤ v) (ha : 0 ≤ a) (hb : 0 ≤ b) (Λ : Finset Site) :
    Chain.Dose (graphOf hν Λ) (field Λ v) (a ∘ Subtype.val) (b ∘ Subtype.val) c where
  nonneg := hc.nonneg
  total := by
    have he := sum_field_le hv (f := fun i => a i * b i) (fun i => mul_nonneg (ha i) (hb i)) Λ
    simp only [← mul_assoc] at he
    exact he.trans hc.total
  plus := row.restrict hc.plus hν hv ha Λ
  minus := row.restrict hc.minus hν hv hb Λ

theorem Separated.restrict (hd : Separated ν v a b S) (hν : Active ν)
    (Λ : Finset Site) :
    Chain.Separated (graphOf hν Λ) (field Λ v) (a ∘ Subtype.val) (b ∘ Subtype.val)
      (fun i j => S i.val j.val) where
  bare i j hij := (response_le_edge hν i j).trans (hd.bare i.val j.val hij)
  split i j k hij hk := hd.split i.val j.val k.val hij hk

theorem Schedule.restrict (h : Schedule ν v w a b L u S) (hν : Active ν)
    (hv : 0 ≤ v) (hw : 0 ≤ w) (Λ : Finset Site) :
    Chain.Schedule (graphOf hν Λ) (field Λ v) (field Λ w) (a ∘ Subtype.val) (b ∘ Subtype.val)
      L u (fun i j => S i.val j.val) where
  scale := Scale.restrict h.scale hν (add_nonneg hv hw) Λ
  outer := Cost.restrict h.outer hν hv (fun i => (h.scale.ha i).le) (fun i => (h.scale.hb i).le) Λ
  inner := Cost.restrict h.inner hν hw (fun i => (h.scale.ha i).le) (fun i => (h.scale.hb i).le) Λ
  sep := Separated.restrict h.sep hν Λ
  forward i j := h.forward i.val j.val
  backward i j := h.backward i.val j.val

end Free

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Odd
