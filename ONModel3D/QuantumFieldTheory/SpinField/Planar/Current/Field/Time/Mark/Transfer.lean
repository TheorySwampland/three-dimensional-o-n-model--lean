module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Mark.Leg
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Component.Definition
import Mathlib.Tactic.Abel

/-! Transfer the excess negative field label of an odd alternating
row to a second copy. The first copy gains either a sampled ordinary
leg or a leg at an existing positive center. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Mark

open StatisticalMechanics.Susceptibility.Average
open StatisticalMechanics.PhaseDiagram.XY (Charge evaluation)
open NonGaussian.Bridge.Arm
open Component (value)

variable {V E : Type} [Fintype V] [Fintype E] (R : Rotor V E)
    {X Y n Z : List V}

omit [Fintype V] [Fintype E] in
private theorem field_list {A B : List V} (hl : A.length < B.length) :
    ∃ L, (B.map some).length = L.length + 1 ∧ charges L = labels A := by
  let k := B.length - A.length - 1
  refine ⟨List.replicate k none ++ A.map some,?_,?_⟩
  · simp only [List.length_map,List.length_append,List.length_replicate]
    unfold k
    omega
  rw [charges_append,charges_map]
  suffices charges (List.replicate k (none : Option V)) = 1 by rw [this,one_mul]
  induction k with
  | zero => rfl
  | succ k ih => rw [List.replicate_succ,charges_cons,ih,endCharge,one_mul]

theorem field_exchange (p r : Charge V) (A B : List V)
    (hl : A.length < B.length) (he : p⁻¹ / r⁻¹ = labels A / labels B) :
    R.read p * R.read r ≤ legSum B (fun z =>
      R.read (p / evaluation z) * R.read (r * evaluation z)) := by
  obtain ⟨L,hL,hc⟩ := field_list hl
  have h := leg R p⁻¹ r⁻¹ none L (B.map some) hL
    (by rw [he,endCharge,one_mul,hc,charges_map])
  rw [read_inv,read_inv,legSum_map] at h
  refine h.trans_eq (legSum_congr fun z _ => ?_)
  rw [endCharge,endCharge,div_one,mul_one,← read_inv R (p⁻¹ * evaluation z),
    ← read_inv R (r⁻¹ / evaluation z),inv_div,div_inv_eq_mul,mul_comm (evaluation z) r]
  congr 2
  apply Additive.ofMul.injective
  simp only [ofMul_inv,ofMul_mul,ofMul_div]
  abel

theorem transfer (hx : X.length = Y.length + 1) (hn : n.length ≤ 1) (hz : Z.length = X.length) :
    value R X Y [] n * R.read (labels X / labels Z) ≤
      legSum X (fun z => value R X Y [] (z :: n) *
        R.read (labels X * evaluation z / labels Z)) +
      legSum Z (fun z => value R X Y [] (z :: n) *
        R.read (labels X * evaluation z / labels Z)) := by
  rw [← legSum_append]
  let p := (labels X ^ 2 * labels ([] : List V)) / (labels Y ^ 2 * labels n)
  let r := labels X / labels Z
  have h := field_exchange R p r (n ++ Y ++ Y) (X ++ Z)
    (by simp only [List.length_append]; omega) (by
      simp only [p,r,labels_nil,mul_one,sq]
      simp only [labels,List.map_append,List.prod_append]
      apply Additive.ofMul.injective
      simp only [ofMul_inv,ofMul_mul,ofMul_div]
      abel)
  refine h.trans_eq (legSum_congr fun z _ => ?_)
  unfold p r value
  rw [labels_cons,div_mul_eq_mul_div (labels X) (labels Z)]
  congr 2
  apply Additive.ofMul.injective
  simp only [ofMul_mul,ofMul_div]
  abel

theorem remove_center {z : V} {X' : List V} (h : X.Perm (z :: X')) (Y n : List V) :
    value R X Y [] (z :: n) = value R X' Y [z] n := by
  have he : labels X = evaluation z * labels X' := (h.map evaluation).prod_eq
  simp only [value,he,labels_nil,mul_one,labels_cons,sq]
  congr 1
  apply Additive.ofMul.injective
  simp only [ofMul_mul,ofMul_div]
  abel

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Mark
