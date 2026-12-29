module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Sensor.Step

/-! Replacing one sensor at a time gives an additive error in total
absolute probabilities. The common transition costs no further error. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Sensor

open Reference Meet MeasureTheory UniqueCFT.Report QFTInfra.Foundation Stress
open Recovery.Letter.Restart (wide)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open scoped Classical

variable {A : Type} [Fintype A] {m : ℕ}

private theorem contract {B : Type} [Fintype B] (p q : Law B) (K : B → Law A) :
    ∑ a, |(p.bind K).mass a - (q.bind K).mass a| ≤ ∑ b, |p.mass b - q.mass b| := by
  simp only [Law.bind_mass,Law.mean,← Finset.sum_sub_distrib,← sub_mul]
  refine (Finset.sum_le_sum fun a _ => Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun b _ => ?_
  simp only [abs_mul,abs_of_pos ((K b).positive _),← Finset.mul_sum,(K b).total,mul_one]
  exact le_rfl

variable {I : Type} [Fintype I] [DecidableEq I]

private theorem single (p q : I → Law A) (i : I) (h : ∀ j, j ≠ i → p j = q j) :
    ∑ x, |(Law.array p).mass x - (Law.array q).mass x| =
      ∑ a, |(p i).mass a - (q i).mass a| := by
  let F (j : I) (a : A) :=
    if j = i then |(p j).mass a - (q j).mass a| else (p j).mass a
  have he (x : I → A) : |(Law.array p).mass x - (Law.array q).mass x| =
      ∏ j, F j (x j) := by
    have hh : ∏ j ∈ Finset.univ.erase i, (q j).mass (x j) =
        ∏ j ∈ Finset.univ.erase i, (p j).mass (x j) :=
      Finset.prod_congr rfl fun j hj => by rw [h j (Finset.mem_erase.mp hj).1]
    simp only [Law.array]
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
      ← Finset.mul_prod_erase _ (fun j => (q j).mass (x j)) (Finset.mem_univ i),
      ← Finset.mul_prod_erase _ (fun j => F j (x j)) (Finset.mem_univ i),hh,
      ← sub_mul,abs_mul,abs_of_nonneg (Finset.prod_nonneg fun j _ => ((p j).positive (x j)).le)]
    exact congrArg₂ (· * ·) (by simp [F])
      (Finset.prod_congr rfl fun j hj => (ite_eq_right (Finset.mem_erase.mp hj).1).symm)
  simp_rw [he]
  rw [← Fintype.prod_sum F,Finset.prod_eq_single i]
  · simp [F]
  · intro j _ hj
    simp only [F,ite_eq_right hj,(p j).total]
  exact fun h => (h (Finset.mem_univ i)).elim

theorem array_bound (p q : I → Law A) :
    ∑ x, |(Law.array p).mass x - (Law.array q).mass x| ≤
      ∑ i, ∑ a, |(p i).mass a - (q i).mass a| := by
  let L (s : Finset I) (j : I) := if j ∈ s then p j else q j
  suffices h : ∀ s : Finset I, ∑ x, |(Law.array (L s)).mass x - (Law.array q).mass x| ≤
      ∑ i ∈ s, ∑ a, |(p i).mass a - (q i).mass a| by
    simpa [L] using h Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simp [L]
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    refine le_trans (Finset.sum_le_sum fun x _ =>
      abs_sub_le _ ((Law.array (L s)).mass x) _) ?_
    rw [Finset.sum_add_distrib,single _ _ i (fun j hj => by simp [L,hj])]
    simpa [L,hi] using add_le_add_right ih (∑ a, |(p i).mass a - (q i).mass a|)

theorem bound (Δ : ℝ) (K : Channel (width m) A) (U V : Reader A) (ω : Field 2) :
    ∑ a, |((step Δ K U).law ω).mass a - ((step Δ K V).law ω).mass a| ≤
      ∑ j : ↥K.cell, ∑ a, |(U.sensor.read (D Δ m ω) j.val).mass a -
        (V.sensor.read (D Δ m ω) j.val).mass a| :=
  let p (W : Reader A) (i : ↥K.cell) := W.sensor.read (D Δ m ω) i.val
  (contract (Law.array (p U)) (Law.array (p V)) K.rule).trans (array_bound (p U) (p V))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Sensor
end
