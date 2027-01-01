module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Stack.Frame.Error
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases

/-! Coordinatewise radial estimates for dot products and oriented frames. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Stack

namespace Portal

open Set Real Filter Biarc Matrix WithLp
open Latitude (widths)
open scoped RealInnerProductSpace

variable {ι : Type} {F : Filter ι} {x y : ι → ℝ → Space} {f g h : ι → ℝ → ℝ}

def VectorBound (F : Filter ι) (x : ι → ℝ → Space) :=
  ∀ j, Bound F (fun i r => x i r j)

namespace VectorBound

theorem make (a : Bound F f) (b : Bound F g) (c : Bound F h) :
    VectorBound F (fun i r => triple (f i r) (g i r) (h i r)) := by
  intro j
  fin_cases j
  · exact a
  · exact b
  · exact c

theorem congr (a : VectorBound F x) (he : ∀ᶠ i in F, ∀ r ∈ widths, x i r = y i r) :
    VectorBound F y := by
  intro j
  apply (a j).congr
  filter_upwards [he] with i hi r hr
  rw [hi r hr]

theorem add (a : VectorBound F x) (b : VectorBound F y) :
    VectorBound F (fun i r => x i r + y i r) :=
  fun j => (a j).add (b j)

theorem sub (a : VectorBound F x) (b : VectorBound F y) :
    VectorBound F (fun i r => x i r - y i r) :=
  fun j => (a j).sub (b j)

theorem scale (a : VectorBound F x) (b : Bound F f) :
    VectorBound F (fun i r => f i r • x i r) :=
  fun j => b.mul (a j)

theorem dot (a : VectorBound F x) (b : VectorBound F y) :
    Bound F (fun i r => ⟪x i r,y i r⟫) := by
  simp only [Biarc.dot,vec3_dotProduct]
  exact (((a 0).mul (b 0)).add ((a 1).mul (b 1))).add ((a 2).mul (b 2))

theorem cross (a : VectorBound F x) (b : VectorBound F y) :
    VectorBound F (fun i r => skew (x i r) (y i r)) :=
  make (((a 1).mul (b 2)).sub ((a 2).mul (b 1)))
    (((a 2).mul (b 0)).sub ((a 0).mul (b 2)))
    (((a 0).mul (b 1)).sub ((a 1).mul (b 0)))

end VectorBound

theorem Bound.scalar_div {x : ι → ℝ} {A : ℝ} (a : Bound F f)
    (h : ∀ᶠ i in F, |x i| ≤ A) :
    Bound F (fun i r => x i * f i r) := (Bound.scalar h).mul a

theorem const_pos {c : ℝ} (hc : 0 < c) : Positive F (fun _ _ => c) :=
  ⟨c,hc,Eventually.of_forall fun _ _ _ => le_rfl⟩

theorem Bound.over (a : Bound F f) {c : ℝ} (hc : 0 < c) :
    Bound F (fun i r => f i r / c) := a.div (Bound.const c) (const_pos hc)

theorem Close.congr {s : ι → ℝ} {k : ι → ℝ → ℝ}
    (a : Close F s f g) (he : ∀ᶠ i in F, ∀ r ∈ widths, f i r = h i r)
    (hk : ∀ᶠ i in F, ∀ r ∈ widths, g i r = k i r) : Close F s h k := by
  refine ⟨a.left.congr he,a.right.congr hk,a.gap.congr ?_⟩
  filter_upwards [he,hk] with i hi hj r hr
  rw [hi r hr,hj r hr]

end Portal

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Stack
end
