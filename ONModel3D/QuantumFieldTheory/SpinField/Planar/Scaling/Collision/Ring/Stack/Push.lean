module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Ring.Stack
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Cloud.Definition
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Ring.Front.Step
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Free.Zero
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Terminal.Assign.Basic

/-! Push a new innermost layer. Keeping only the successor indices
preserves the total field and every vacuum factor of the old stack.
At the empty stack, the two sheets are independent. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Ring.Stack

open Filter NonGaussian Replica
open Free (Legs)

theorem empty_total (M : ℝ) : empty.total M = 0 :=
  Fin.sum_univ_zero (cost M empty.dose)

theorem push_total (S : Stack) (r : ℝ) (D : Zone) (t M : ℝ) :
    (S.push r D t).total M = M * |t| + S.total M := by
  exact Fin.sum_univ_succ (n := S.length) (cost M (S.push r D t).dose)

variable {ν : State}

theorem read_empty (hν : IsFreeBoundaryState betaChi ν) (z : UnitFn) (n : ℕ) (P N : Legs) :
    empty.read ν z n P N =
      Cloud.site ν z n (tags true P) (tags true N) *
        Cloud.site ν z n (tags false P) (tags false N) := by
  have hz : Layer.total (empty.field z n) Finset.univ = 0 := Fin.sum_univ_zero (empty.field z n)
  have hv : Layer.vacuum ν (empty.field z n) Finset.univ = 1 :=
    Fin.prod_univ_zero (fun j => Free.mass ν (empty.field z n j))
  rw [read,scaled,Layer.read,hz,hv,div_one,Free.physical_zero hν,Cloud.site,Cloud.site]
  rw [mul_mul_mul_comm (spinUnit z n ^ _) _ (spinUnit z n ^ _),← pow_add,
    add_add_add_comm,Terminal.tags_length_add,Terminal.tags_length_add]

private theorem tail_read (S : Stack) (r : ℝ) (D : Zone) (t : ℝ)
    (ν : State) (z : UnitFn) (n : ℕ) (P N : Legs) :
    scaled ν z n (fields (S.push r D t).zone z n (S.push r D t).dose)
      (Finset.univ.map (Fin.succEmb S.length)) P N = S.read ν z n P N := by
  simp only [read,scaled,Layer.read,Layer.total,Layer.vacuum,field,fields,push,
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
theorem ValidAt.step (hp : (S.push r D t).ValidAt Γ C M T η) (h : Control ν z Γ)
    (hc : CapacityAt ν z Γ C M)
    (hR : ∀ u ∈ R, 0 < u) :
    ∀ᶠ n : ℕ in Γ.net, ∀ {b : Site → ℝ} {P N : Legs} {d : ℕ},
      Range R b → Front n (S.push r D t).radius (S.push r D t).zone b P N →
      P.length ≤ d → N.length ≤ d →
      |(S.push r D t).read ν z n P N -
        (S.read ν z n P N + t * D.sum n (S.mark ν z n P N))| ≤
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
  filter_upwards [PlanAt.step hp h hc hR] with n hn b P N d hb hf hP hN
  have ht := hn hb hf hP hN h0
  rw [he,tail_read S r D t ν z n P N,tail_mark S r D t ν z n P N] at ht
  exact ht

theorem Valid.step (hp : (S.push r D t).Valid Δ C M T η) (h : Regular ν z Δ)
    (hg : GridLimit ν z (powerKernel Δ)) (hc : Capacity ν z Δ C M)
    (hR : ∀ u ∈ R, 0 < u) :
    ∀ᶠ n : ℕ in atTop, ∀ {b : Site → ℝ} {P N : Legs} {d : ℕ},
      Range R b → Front n (S.push r D t).radius (S.push r D t).zone b P N →
      P.length ≤ d → N.length ≤ d →
      |(S.push r D t).read ν z n P N -
        (S.read ν z n P N + t * D.sum n (S.mark ν z n P N))| ≤
        Layer.penalty d T * (M * |t|)^2 * mass Δ b P N :=
  hp.general.step (h.control hg) hc.general hR

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Ring.Stack
