module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Heat.Board.Double.Cycle

/-! Group the paired spins into complete time columns. The spatial
edge formulas distinguish an ordinary bond, its already counted
reverse, and the marked or idle boundary of a retained tile. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Balance.Heat.Board.Double

open NonGaussian (betaChi)
open Scaling.Equator.Loop.Time.Light.Slab
open Matrix Finset
open scoped MatrixOrder Kronecker Matrix.Norms.L2Operator
open scoped Classical

abbrev Column (n m : ℕ) := Fin m → Pair n

abbrev Pattern (n m : ℕ) := Fin m → Option (Pair n)

variable {n m : ℕ}

def siteWeight [NeZero m] (x : Column n m) : ℝ :=
  ∏ t, mass n * parallel n (x t) (x (t+1))

def across (x y : Column n m) : ℝ := ∏ t, parallel n (x t) (y t)

def port (p : Pattern n m) (x : Column n m) : ℝ := ∏ t, endWeight n (p t) (x t)

theorem across_comm (x y : Column n m) : across x y = across y x := by
  exact Finset.prod_congr rfl fun _ _ =>
    congrArg₂ (· * ·) (bond_comm n _ _) (bond_comm n _ _)

variable {X : Type} (d : Double X) (n m : ℕ)

def arrange : (d.Site → Column n m) ≃ (Fin m → d.Tables n) where
  toFun u t := (fun a => (u a t).1,fun a => (u a t).2)
  invFun v a t := d.row n (v t) a
  left_inv _ := rfl
  right_inv _ := rfl

def sideWeight (j : Fin 2) (p : Fin m → d.Signs n j) (u : d.Site → Column n m) (x : X) :
    ℝ := ∏ t, d.edge n j (p t) (d.arrange n m u t) x

theorem side_across (j : Fin 2) (p : Fin m → d.Signs n j) (u : d.Site → Column n m)
    (a b : d.Site) (h : d.step j a.val = b.val) :
    d.sideWeight n m j p u a.val = across (u a) (u b) := by
  have left (x : d.Site) : d.origin x.val = x := Subtype.ext (d.origin_left x.property)
  have hn : ¬ d.side (d.step j a.val) ≠ d.side a.val := by rw [h,a.property,b.property]; simp
  refine Finset.prod_congr rfl fun t _ => ?_
  rw [edge,dite_eq_right hn,ite_eq_left a.property,h,left,left]
  rfl

theorem side_reverse (j : Fin 2) (p : Fin m → d.Signs n j) (u : d.Site → Column n m)
    (a b : d.Site) (h : d.step j (d.rev a.val) = d.rev b.val) :
    d.sideWeight n m j p u (d.rev a.val) = 1 := by
  have hn : ¬ d.side (d.step j (d.rev a.val)) ≠ d.side (d.rev a.val) := by
    rw [h,d.flip,d.flip,a.property,b.property]; simp
  have ha : ¬ d.side (d.rev a.val) = false := by simp [d.flip,a.property]
  exact Finset.prod_eq_one fun _ _ => by rw [edge,dite_eq_right hn,ite_eq_right ha]

theorem side_port (j : Fin 2) (p : Fin m → d.Signs n j) (u : d.Site → Column n m)
    (x : d.Cut j) :
    d.sideWeight n m j p u x.val = port (fun t => d.mark n j (p t) x) (u (d.bind j x)) := by
  simp only [sideWeight,edge,dite_eq_left x.property]
  rfl

variable [Fintype X]

def axis (j : Fin 2) (p : Fin m → d.Signs n j) (u : d.Site → Column n m) (a : d.Site) : ℝ :=
  d.sideWeight n m j p u a.val * d.sideWeight n m j p u (d.rev a.val)

private theorem axis_product (j : Fin 2) (p : Fin m → d.Signs n j)
    (u : d.Site → Column n m) :
    (∏ t, ∏ x, d.edge n j (p t) (d.arrange n m u t) x) =
      ∏ a, d.axis n m j p u a := by
  rw [Finset.prod_comm,Layer.product_split d.side d.rev d.flip d.involutive]
  simp only [axis,sideWeight,Finset.prod_mul_distrib]

variable [NeZero m]

def columns (p : Fin m → d.Signs n 1) (u : d.Site → Column n m) : ℝ :=
  ∏ a, siteWeight (u a) * d.axis n m 0 (fun _ => none) u a * d.axis n m 1 p u a

theorem cycle_columns (p : Fin m → d.Signs n 1) (u : d.Site → Column n m) :
    d.cycle n p (d.arrange n m u) = d.columns n m p u := by
  unfold cycle columns
  rw [Finset.prod_mul_distrib,Finset.prod_mul_distrib,Finset.prod_comm,
    d.axis_product n m 0 (fun _ => none) u,d.axis_product n m 1 p u]
  simp only [siteWeight,Finset.prod_mul_distrib]
  rfl

omit [NeZero m] in
theorem active_columns (L g : ℕ) [NeZero (2*L+2*g)] (i j k l : Fin L → d.Ports n 1) :
    Time.active (d.layer n) L g (i,j) (k,l) =
      ∑ u, d.columns n (2*L+2*g) (Time.loop L g (fun t => (i t,k t)) (fun t => (j t,l t))) u := by
  rw [d.active_cycle,← (d.arrange n (2*L+2*g)).sum_comp]
  exact Finset.sum_congr rfl fun u _ => d.cycle_columns _ _ _ u

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Balance.Heat.Board.Double
end
