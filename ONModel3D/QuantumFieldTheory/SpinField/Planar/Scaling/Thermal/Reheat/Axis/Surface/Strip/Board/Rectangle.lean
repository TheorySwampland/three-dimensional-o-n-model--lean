module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Board.Column
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Heat.Board.Space.Orientation
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Heat.Board.Space.Orientation

/-! Thermal rectangular weights and covariance under reversal of either coordinate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Board.Space

open Equator.Loop.Time.Light.Slab
open Planar.Recovery.Plane.Balance.Heat.Board
open Matrix Finset
open scoped Classical Matrix.Norms.L2Operator

variable (β : Length.Band)

open Planar.Recovery.Plane.Balance.Heat.Board.Space
  (Line Label Rect endpoint Oriented)

open Strip.Board.Double (siteWeight across across_comm port)

variable {n m : ℕ} {w h : ℕ+}

def inside (u : Line n m w) : ℝ :=
  ∏ i : Fin (w.val-1), across β (u ⟨i.val,by omega⟩) (u ⟨i.val+1,by omega⟩)

def join (u v : Line n m w) : ℝ := ∏ i, across β (u i) (v i)

def cover (p : Label n m w) (u : Line n m w) : ℝ := ∏ i, port β (p i) (u i)

def idle (u : Line n m w) : ℝ := cover β (fun _ _ => none) u

def body [NeZero m] (u : Rect n m w h) : ℝ :=
  (∏ i, ∏ j, siteWeight β (u i j)) * (∏ j, inside β (fun i => u i j)) * (∏ i, inside β (u i))

theorem join_comm (u v : Line n m w) : join β u v = join β v u :=
  Finset.prod_congr rfl fun _ _ => across_comm β _ _

theorem inside_reverse (u : Line n m w) :
    inside β (fun i => u i.rev) = inside β u := by
  unfold inside
  rw [← Equiv.prod_comp (Fin.revPerm : Equiv.Perm (Fin (w.val-1)))
    (fun i => across β (u ⟨i.val,by omega⟩) (u ⟨i.val+1,by omega⟩))]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [across_comm]
  apply congrArg₂ (across β) <;> apply congrArg u <;> apply Fin.ext <;>
    simp only [Fin.revPerm_apply,Fin.val_rev] <;> omega

theorem line_product (u : Line n m w) (f g : Fin w.val → ℝ)
    (hf : ∀ i : Fin w.val, ∀ (hi : i.val+1 < w.val), f i = across β (u i) (u ⟨i.val+1,hi⟩))
    (hg : ∀ i : Fin w.val, i.val ≠ 0 → g i = 1) :
    (∏ i, f i * g i) = inside β u * f (endpoint w true) * g (endpoint w false) := by
  rw [Finset.prod_mul_distrib]
  have h0 : (∏ i, g i) = g (endpoint w false) :=
    Finset.prod_eq_single_of_mem _ (Finset.mem_univ _) fun i _ hi =>
      hg i (fun he => hi (Fin.ext he))
  rw [h0]
  refine congrArg (· * _) ?_
  obtain ⟨k,hk⟩ := w
  cases k with
  | zero => exact (lt_irrefl _ hk).elim
  | succ k =>
    refine (Fin.prod_univ_castSucc (n := k) f).trans ?_
    have hl : endpoint ⟨k+1,hk⟩ true = Fin.last k := by
      exact Fin.ext rfl
    rw [hl]
    refine congrArg (· * f (Fin.last k)) ?_
    exact Finset.prod_congr rfl fun i _ => hf i.castSucc (Nat.succ_lt_succ i.isLt)

variable {W H : ℕ+} {s r : Bool} {e : Fin w.val ≃ Fin W.val} {f : Fin h.val ≃ Fin H.val}

theorem oriented_inside (he : Oriented s e) (x : Line n m W) :
    inside β (fun i => x (e i)) = inside β x := by
  obtain ⟨rfl,rfl⟩ := he.spec
  cases s
  · rfl
  · exact inside_reverse β x

theorem oriented_body [NeZero m] (he : Oriented s e) (hf : Oriented r f) (x : Rect n m W H) :
    body β (fun i j => x (e i) (f j)) = body β x := by
  unfold body
  refine congrArg₂ (· * ·) (congrArg₂ (· * ·) ?_ ?_) ?_
  · refine Eq.trans ?_ (e.prod_comp (fun i => ∏ j, siteWeight β (x i j)))
    exact Finset.prod_congr rfl fun i _ => f.prod_comp (fun j => siteWeight β (x (e i) j))
  · refine Eq.trans ?_ (f.prod_comp (fun j => inside β (fun i => x i j)))
    exact Finset.prod_congr rfl fun j _ => oriented_inside β he (fun i => x i (f j))
  · refine Eq.trans ?_ (e.prod_comp (fun i => inside β (x i)))
    exact Finset.prod_congr rfl fun i _ => oriented_inside β hf (x (e i))

theorem idle_comp (e : Fin w.val ≃ Fin W.val) (x : Line n m W) :
    idle β (fun i => x (e i)) = idle β x :=
  e.prod_comp (fun i => port β (fun _ => none) (x i))

theorem join_comp (e : Fin w.val ≃ Fin W.val) (x y : Line n m W) :
    join β (fun i => x (e i)) (fun i => y (e i)) = join β x y :=
  e.prod_comp (fun i => across β (x i) (y i))

theorem cover_comp (e : Fin w.val ≃ Fin W.val) (p : Label n m W) (x : Line n m W) :
    cover β (fun i => p (e i)) (fun i => x (e i)) = cover β p x :=
  e.prod_comp (fun i => port β (p i) (x i))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Board.Space
end
