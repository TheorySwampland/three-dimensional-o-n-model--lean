module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Board.Cycle
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Heat.Board.Relabel

/-! Assemble complete thermal columns and bound time modes on any common labels. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Board.Double

open Matrix Finset
open Equator.Loop.Time.Light.Slab
open Planar.Recovery.Plane.Balance
open Planar.Recovery.Plane.Balance.Heat.Board
open scoped MatrixOrder Kronecker Matrix.Norms.L2Operator Classical

variable (β : Length.Band)

open Planar.Recovery.Plane.Balance.Heat.Board.Double (Column mass)
open Real

variable {n m : ℕ}

def siteWeight [NeZero m] (x : Column n m) : ℝ :=
  ∏ t, mass n * parallel β n (x t) (x (t+1))

def across (x y : Column n m) : ℝ := ∏ t, parallel β n (x t) (y t)

def port (p : Planar.Recovery.Plane.Balance.Heat.Board.Double.Pattern n m) (x : Column n m) : ℝ := ∏ t, endWeight β n (p t) (x t)

theorem across_comm (x y : Column n m) : across β x y = across β y x := by
  exact Finset.prod_congr rfl fun _ _ =>
    congrArg₂ (· * ·) (bond_comm β n _ _) (bond_comm β n _ _)

variable {X : Type} (d : Double X) (n m : ℕ)

def sideWeight (j : Fin 2) (p : Fin m → d.Signs n j) (u : d.Site → Column n m) (x : X) :
    ℝ := ∏ t, edge β d n j (p t) (d.arrange n m u t) x

theorem side_across (j : Fin 2) (p : Fin m → d.Signs n j) (u : d.Site → Column n m)
    (a b : d.Site) (h : d.step j a.val = b.val) :
    sideWeight β d n m j p u a.val = across β (u a) (u b) := by
  have left (x : d.Site) : d.origin x.val = x := Subtype.ext (d.origin_left x.property)
  have hn : ¬ d.side (d.step j a.val) ≠ d.side a.val := by rw [h,a.property,b.property]; simp
  refine Finset.prod_congr rfl fun t _ => ?_
  rw [edge,dite_eq_right hn,ite_eq_left a.property,h,left,left]
  rfl

theorem side_reverse (j : Fin 2) (p : Fin m → d.Signs n j) (u : d.Site → Column n m)
    (a b : d.Site) (h : d.step j (d.rev a.val) = d.rev b.val) :
    sideWeight β d n m j p u (d.rev a.val) = 1 := by
  have hn : ¬ d.side (d.step j (d.rev a.val)) ≠ d.side (d.rev a.val) := by
    rw [h,d.flip,d.flip,a.property,b.property]; simp
  have ha : ¬ d.side (d.rev a.val) = false := by simp [d.flip,a.property]
  exact Finset.prod_eq_one fun _ _ => by rw [edge,dite_eq_right hn,ite_eq_right ha]

theorem side_port (j : Fin 2) (p : Fin m → d.Signs n j) (u : d.Site → Column n m)
    (x : d.Cut j) :
    sideWeight β d n m j p u x.val = port β (fun t => d.mark n j (p t) x) (u (d.bind j x)) := by
  simp only [sideWeight,edge,dite_eq_left x.property]
  rfl

variable [Fintype X]

def axis (j : Fin 2) (p : Fin m → d.Signs n j) (u : d.Site → Column n m) (a : d.Site) : ℝ :=
  sideWeight β d n m j p u a.val * sideWeight β d n m j p u (d.rev a.val)

private theorem axis_product (j : Fin 2) (p : Fin m → d.Signs n j)
    (u : d.Site → Column n m) :
    (∏ t, ∏ x, edge β d n j (p t) (d.arrange n m u t) x) =
      ∏ a, axis β d n m j p u a := by
  rw [Finset.prod_comm,Layer.product_split d.side d.rev d.flip d.involutive]
  simp only [axis,sideWeight,Finset.prod_mul_distrib]

variable [NeZero m]

def columns (p : Fin m → d.Signs n 1) (u : d.Site → Column n m) : ℝ :=
  ∏ a, siteWeight β (u a) * axis β d n m 0 (fun _ => none) u a * axis β d n m 1 p u a

theorem cycle_columns (p : Fin m → d.Signs n 1) (u : d.Site → Column n m) :
    cycle β d n p (d.arrange n m u) = columns β d n m p u := by
  unfold cycle columns
  rw [Finset.prod_mul_distrib,Finset.prod_mul_distrib,Finset.prod_comm,
    axis_product β d n m 0 (fun _ => none) u,axis_product β d n m 1 p u]
  simp only [siteWeight,Finset.prod_mul_distrib]
  rfl

omit [NeZero m] in
theorem active_columns (L g : ℕ) [NeZero (2*L+2*g)] (i j k l : Fin L → d.Ports n 1) :
    Time.active (layer β d n) L g (i,j) (k,l) =
      ∑ u, columns β d n (2*L+2*g) (Time.loop L g (fun t => (i t,k t)) (fun t => (j t,l t))) u := by
  rw [active_cycle β d,← (d.arrange n (2*L+2*g)).sum_comp]
  exact Finset.sum_congr rfl fun u _ => cycle_columns β d _ _ _ u

section

variable {X : Type} [Fintype X] [DecidableEq X] (d : Double X) (n : ℕ)

theorem modes (L t m : ℕ+) (g : ℕ) (ht : t.val = 2*L.val + 2*g)
    {C r s ε : ℝ} (hs : 0 < s) (hm : (m.val : ℝ) ≤ g*s)
    (hb : log (Periodic.Z β n (2*L) (d.step 0) (d.step 1)) -
        (2*L:ℕ+).val * log ‖Periodic.transfer β n (d.step 0) (d.step 1)‖ ≤ 2*(C*r))
    (hu : log (Periodic.Z β n m (d.step 0) (d.step 1)) -
        m.val * log ‖Periodic.transfer β n (d.step 0) (d.step 1)‖ ≤ ε*r/2)
    {I : Type} [Fintype I] [DecidableEq I] (e : I ≃ (Fin L.val → d.Ports n 1)) :
    Heat.Modes ((Periodic.Z β n t (d.step 0) (d.step 1))⁻¹ •
      (Time.active (layer β d n) L.val g).submatrix (e.prodCongr e) (e.prodCongr e)) C r s ε := by
  obtain ⟨hp,he,_⟩ := transfer_data β d n
  exact (Time.modes (layer β d n) L.val g hp he.le (Periodic.transfer_norm_pos β n _ _)
    (Periodic.Z_pos β n t _ _) hs hm (time_bound β d n L t g ht hb)
      (time_moment β d n m hu)).relabel e

end

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Board.Double
end
