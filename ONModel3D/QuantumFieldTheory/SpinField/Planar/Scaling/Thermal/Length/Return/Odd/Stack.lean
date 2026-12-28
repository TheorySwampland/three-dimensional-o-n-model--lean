module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Odd.Front
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Ring.Stack.Push

/-! Adding the innermost shell on one thermal row. The
remaining stack keeps its original vacuum factors. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Odd

open Collision Filter Collision.Replica
open Collision.Replica.Free (Legs)
open Collision.Ring (Stack Zone Gauge Range Front scaled fields massAt marked)

variable {ν : Path}

private theorem tail_read (S : Stack) (r : ℝ) (D : Zone) (t : ℝ)
    (ν : State) (z : UnitFn) (n : ℕ) (P N : Legs) :
    scaled ν z n (fields (S.push r D t).zone z n (S.push r D t).dose)
      (Finset.univ.map (Fin.succEmb S.length)) P N = S.read ν z n P N := by
  simp only [Stack.read,scaled,Layer.read,Layer.total,Layer.vacuum,Stack.field,fields,Stack.push,
    Finset.sum_map,Finset.prod_map,Fin.coe_succEmb,Fin.cons_succ]

private theorem tail_mark (S : Stack) (r : ℝ) (D : Zone) (t : ℝ)
    (ν : State) (z : UnitFn) (n : ℕ) (P N : Legs) :
    marked ν z n (fields (S.push r D t).zone z n (S.push r D t).dose)
      (Finset.univ.map (Fin.succEmb S.length)) P N = S.mark ν z n P N := by
  funext i
  unfold marked
  exact Finset.sum_congr rfl fun _ _ => tail_read S r D t ν z n _ _

variable {S : Stack} {r t : ℝ} {D : Zone} {z : UnitFn} {Γ : Gauge} {Δ C M T η : ℝ} {R : Finset ℝ}

/-- The insertion error is quadratic in the dose of the new layer. -/
theorem step (hp : (S.push r D t).ValidAt Γ C M T η) (h : Control ν z Γ)
    (hc : CapacityAt ν z Γ C M)
    (hR : ∀ u ∈ R, 0 < u) :
    ∀ᶠ n : ℕ in Γ.net, ∀ {b : Site → ℝ} {P N : Legs} {d : ℕ},
      Range R b → Front n (S.push r D t).radius (S.push r D t).zone b P N →
      P.length ≤ d → N.length ≤ d →
      |(S.push r D t).read (ν n) z n P N -
        (S.read (ν n) z n P N + t * D.sum n (S.mark (ν n) z n P N))| ≤
        Layer.penalty d T * (M * |t|)^2 * massAt Γ b P N := by
  let j : Fin (S.push r D t).length := (0 : Fin (S.length + 1))
  let s : Finset (Fin (S.push r D t).length) := Finset.univ.map (Fin.succEmb S.length)
  have h0 : j ∉ s := by
    change 0 ∉ Finset.univ.map (Fin.succEmb S.length)
    simp [Fin.coe_succEmb]
  have he : insert j s = Finset.univ := by
    change insert 0 (Finset.univ.map (Fin.succEmb S.length)) = Finset.univ
    rw [Fin.univ_succ,Finset.cons_eq_insert]
    rfl
  filter_upwards [advance hp h hc hR] with n hn b P N d hb hf hP hN
  have ht := hn hb hf hP hN h0
  rw [he,tail_read S r D t (ν n) z n P N,tail_mark S r D t (ν n) z n P N] at ht
  exact ht

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Odd
