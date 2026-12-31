module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Jet.Product

/-! Sample each lower-degree input on its own set of directions
and collect the disjoint union of these sets. A single expansion on
this finite family accounts for every mixed coefficient. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Jet

open Finset Reference Meet.Weight
open Update.Power (Pair Form extract update_form)
open Word.Arm (Sampling)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open scoped Classical

variable {A X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (u : ∀ i, Sampling X (i+1)) {s n d : ℕ} {v : X → ℕ → Pair A s}

include u in
theorem curve_grade {P : Pair A s → Pair A s} (hp : Form d P) (hd : d ≤ n+1)
    (hv : ∀ i < n, Graded (i+1) (fun x => v x i)) :
    Graded (n+1) (fun x => extract ((n+1)^2) (n+1) (fun t => P (curve (v x) n t))) := by
  let I := Σ i : Fin n, Fin (u i.val).n
  let r (i : I) := i.1.val+1
  let p (i : I) : Coeff X ℝ (r i) := (u i.1.val).restore (Pi.single i.2 1)
  let V (i : I) := v ((u i.1.val).point i.2) i.1.val
  have hr (w : Fin d → I) : ∑ j, r (w j) ≤ (n+1)^2 := by
    refine (sum_le_sum (g := fun _ => n+1) (fun i _ =>
      Nat.succ_le_succ (w i).1.isLt.le)).trans ?_
    rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul,sq]
    exact Nat.mul_le_mul_right _ hd
  have he (x : X) (t : ℝ) :
      curve (v x) n t = ∑ i : I, (t^r i * p i (fun _ => x)) • V i := by
    rw [curve,Fintype.sum_sigma]
    refine sum_congr rfl fun i _ => ?_
    have hi : v x i.val = assemble (u i.val) (fun j => v ((u i.val).point j) i.val) x :=
      (hv _ i.isLt (u i.val) x).symm
    rw [hi,assemble,smul_sum]
    exact sum_congr rfl fun j _ => smul_smul _ _ _
  simp_rw [he]
  exact weighted hp V r p hr _

variable [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {m : ℕ} {K : Channel (width m) A} {q : ℕ → Letters A} {κ : ℝ}
    (hc : Meet.Mixing.Interior K) (hκ : 0 < κ) (hq : ∀ i, Lower (q i) κ)

include u in
theorem source_grade {Y : X → Field q} {F : X → Law A s} (j : ℕ)
    (hv : ∀ i < n, Graded (i+1) (fun x => point hκ hq (Y x) (F x) j i)) :
    Graded (n+1) (fun x => source hc hκ hq (Y x) (F x) n j) := by
  refine Graded.sum (f := fun d x => term hc hκ hq (point hκ hq (Y x) (F x) j) j n d)
    (S := range n) fun d hd => ?_
  exact curve_grade u (update_form hc (Meet.Reading.positive (hq j) hκ) (Meet.Reading.positive (hq (j+1)) hκ) s (d+1)) (by have := mem_range.mp hd; omega) hv

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Jet
end
