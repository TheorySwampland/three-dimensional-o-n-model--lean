module

public import ONModel3D.StatisticalMechanics.Cylinder.Band.Schwarz
public import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic

/-! A product on the positive half and a reflected product give a
single equally spaced run, after a common translation. No divisibility
of the width by the spacing is needed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Band

open MeasureTheory PhaseDiagram Finset
open FixedCenter.Large (prismMap)
open Periodic (T law)

variable {N L : ℕ+} {n q a b d : ℕ} {β : ℝ} {F : Row N L n → ℝ}

def strip (F : Row N L n → ℝ) (d b : ℕ) (σ : T n L → Spin N) :=
  ∏ j ∈ range b, F (row ((d/2 + j*d : ℕ) : ZMod L.val) σ)

theorem continuous_strip (hF : Continuous F) (d b : ℕ) : Continuous (strip F d b) :=
  continuous_finsetProd _ fun _ _ => hF.comp (continuous_row _ _ _)

theorem depends_strip (F : Row N L n → ℝ) (hb : 2*b*d ≤ L.val) :
    DependsOn (strip F d b) (half n L (d%2)) := by
  intro σ τ h
  refine prod_congr rfl fun j hj => depends_row F ?_ h
  have hs := Nat.mul_le_mul_right d (Nat.succ_le_of_lt (mem_range.mp hj))
  rw [Nat.succ_mul] at hs
  rw [Nat.mul_assoc] at hb
  omega

theorem row_shift (σ : T n L → Spin N) (x y : ZMod L.val) :
    row y (torusShift (0,x,0) σ) = row (x+y) σ := by
  funext t
  simp [row,torusShift]

theorem row_reverse (σ : T n L → Spin N) (q : ℕ) (x : ZMod L.val) :
    row x (reverse q σ) = row (reflect q x) σ := rfl

def offset (L : ℕ+) (d b : ℕ) : ZMod L.val :=
  ((b*d : ℕ) : ZMod L.val) - ((d/2 : ℕ) : ZMod L.val)

theorem offset_add (L : ℕ+) (d b j : ℕ) :
    offset L d b + ((d/2 + j*d : ℕ) : ZMod L.val) = (((b+j)*d : ℕ) : ZMod L.val) := by
  rw [offset,Nat.add_mul,Nat.cast_add,Nat.cast_add]
  abel

theorem offset_reflect (L : ℕ+) (d b j : ℕ) (hj : j < b) :
    offset L d b + reflect (d%2) ((d/2+j*d : ℕ) : ZMod L.val) =
      (((b-1-j)*d : ℕ) : ZMod L.val) := by
  have h : b*d = (b-1-j)*d + (d/2 + (d%2) + (d/2+j*d)) := by
    have he : b*d = ((b-1-j)+(1+j))*d := congrArg (· * d) (by omega)
    rw [he,Nat.add_mul,Nat.add_mul 1,one_mul]
    omega
  rw [offset,h,Nat.cast_add,Nat.cast_add,Nat.cast_add,reflect]
  abel

theorem unfold_strip (F : Row N L n → ℝ) (d a b : ℕ) (σ : T n L → Spin N) :
    strip F d a (torusShift (0,offset L d b,0) σ) *
      strip F d b (reverse (d%2) (torusShift (0,offset L d b,0) σ)) =
    ∏ j ∈ range (b+a), F (row ((j*d : ℕ) : ZMod L.val) σ) := by
  simp only [strip,row_reverse,row_shift,offset_add]
  rw [prod_range_add,mul_comm]
  congr 1
  rw [← prod_range_reflect (fun j => F (row ((j*d : ℕ) : ZMod L.val) σ)) b]
  refine prod_congr rfl fun j hj => ?_
  rw [offset_reflect L d b j (mem_range.mp hj)]

variable [NeZero n]

def run (β : ℝ) (F : Row N L n → ℝ) (d b : ℕ) : ℝ :=
  ∫ σ, ∏ j ∈ range b, F (row ((j*d : ℕ) : ZMod L.val) σ) ∂law N L β n

theorem pair_strip (β : ℝ) (hF : Continuous F) (d a b : ℕ) :
    pair β (d%2) (strip F d a) (strip F d b) = run β F d (b+a) := by
  have h := (stationary_torusLaw N β (prismMap n L.val)).integral_shift (0,offset L d b,0)
    ((continuous_strip hF d a).mul ((continuous_strip hF d b).comp
      (continuous_reverse N L n (d%2))))
  exact h.symm.trans (integral_congr_ae <| ae_of_all _ (unfold_strip F d a b))

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Band
end
