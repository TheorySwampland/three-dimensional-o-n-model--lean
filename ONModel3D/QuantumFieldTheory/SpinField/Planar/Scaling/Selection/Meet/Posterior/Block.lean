module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Series.Product
import Mathlib.Tactic.Abel

/-! Assemble the real potential and backward reading equations in the
same coordinates. The posterior coefficients act on signed readings,
so the mixed term is an actual multilinear block. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Posterior

open Asymptotics Real Filter Finset
open scoped Topology

open ContinuousMultilinearMap

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

abbrev Layers (E F : Type*) := (E × F) × (E × F)

def potential (E F : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] : Layers E F →L[ℝ] E :=
  (ContinuousLinearMap.fst ℝ E F).comp (ContinuousLinearMap.fst ℝ (E × F) (E × F))

def future (E F : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] : Layers E F [×1]→L[ℝ] F :=
  (continuousMultilinearCurryFin1 ℝ (Layers E F) F).symm
    ((ContinuousLinearMap.snd ℝ E F).comp (ContinuousLinearMap.snd ℝ (E × F) (E × F)))

def first (p : FormalMultilinearSeries ℝ E G) : E →L[ℝ] G :=
  continuousMultilinearCurryFin1 ℝ E G (p 1)

theorem first_apply (p : FormalMultilinearSeries ℝ E G) (x : E) :
    first p x = p 1 (fun _ => x) := rfl

/-- The current side of the linearized pair. The potential propagates
forward and the signed reading propagates backwards. -/
def current (A : E →L[ℝ] E) (B : E →L[ℝ] F) : E × F →L[ℝ] E × F :=
  (A.comp (ContinuousLinearMap.fst ℝ E F)).prod
    (B.comp (ContinuousLinearMap.fst ℝ E F) - ContinuousLinearMap.snd ℝ E F)

/-- The other side uses just the zeroth coefficient of the posterior. -/
def nextLayer (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (C : F →L[ℝ] F) : E × F →L[ℝ] E × F :=
  (ContinuousLinearMap.fst ℝ E F).prod (-(C.comp (ContinuousLinearMap.snd ℝ E F)))

variable (T : FormalMultilinearSeries ℝ E E)
    (L : FormalMultilinearSeries ℝ E (F →L[ℝ] F)) (Q : F)

def baseline := L 0 0

def feedback := (ContinuousLinearMap.apply ℝ F Q).comp (first L)

def left := current (first T) (feedback L Q)

def right := nextLayer E (baseline L)

theorem left_apply (x : E × F) : left T L Q x =
    (T 1 (fun _ => x.1), L 1 (fun _ => x.1) Q - x.2) := rfl

theorem right_apply (x : E × F) : right L x = (x.1, -baseline L x.2) := rfl

/-- A homogeneous posterior coefficient at the current potential,
paired with the variation of the *next* reading. -/
def cross (k : ℕ) : Layers E F [×(k+1)]→L[ℝ] F :=
  Path.Series.block (ContinuousLinearMap.id ℝ (F →L[ℝ] F)) rfl
    (L.compContinuousLinearMap (potential E F) k) (future E F)

theorem cross_diag (k : ℕ) (x : Layers E F) :
    cross L k (fun _ => x) = L k (fun _ => x.1.1) x.2.2 := rfl

/-- The local two-layer nonlinearity with both first variations
already moved to the linear equations. -/
def update : FormalMultilinearSeries ℝ (Layers E F) (E × F)
  | 0 => 0
  | 1 => 0
  | k+2 =>
    (T.compContinuousLinearMap (potential E F) (k+2)).prod
      ((ContinuousLinearMap.apply ℝ F Q).compContinuousMultilinearMap
        (L.compContinuousLinearMap (potential E F) (k+2)) + cross L (k+1))

theorem diagonal (k : ℕ) (x : Layers E F) :
    update T L Q (k+2) (fun _ => x) = (T (k+2) (fun _ => x.1.1),
      L (k+2) (fun _ => x.1.1) Q + L (k+1) (fun _ => x.1.1) x.2.2) := rfl

theorem advance (p : FormalMultilinearSeries ℝ E G) (n : ℕ) (v : E) :
    p.partialSum (n+1) v = p.partialSum n v + p n (fun _ => v) :=
  sum_range_succ _ _

/-- Exact finite-order identity. The posterior applied to the whole
next reading produces one extra term of total degree k+2. It must
be removed even when the current potential is very small. -/
theorem identity {Q₀ : F} (hT : T 0 = 0) (hQ : baseline L Q = Q₀)
    (x x' : E × F) (k : ℕ) :
    right L x' - left T L Q x - (update T L Q).partialSum (k+2) (x,x') =
      (x'.1 - T.partialSum (k+2) x.1,
        x.2 + Q₀ - L.partialSum (k+2) x.1 (x'.2 + Q) + L (k+1) (fun _ => x.1) x'.2) := by
  induction k with
  | zero =>
    have hl : L 0 (fun _ => x.1) = baseline L := congrArg (L 0) (Subsingleton.elim _ _)
    have hu : (update T L Q).partialSum 2 (x,x') = 0 := by
      rw [advance _ 1,advance _ 0]
      simp [FormalMultilinearSeries.partialSum,update]
    rw [Nat.zero_add,Nat.zero_add,hu,sub_zero,right_apply,left_apply]
    rw [advance T 1,advance T 0,advance L 1,advance L 0]
    simp only [FormalMultilinearSeries.partialSum,sum_range_zero,hT,hl,
      _root_.zero_apply,zero_add,Prod.mk_sub_mk,_root_.add_apply,map_add,hQ]
    congr 1
    abel
  | succ k ih =>
    rw [advance (update T L Q),sub_add_eq_sub_sub,ih,diagonal,
      advance T (k+2),advance L (k+2)]
    simp only [Prod.mk_sub_mk,_root_.add_apply,map_add]
    congr 1 <;> abel

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Posterior
