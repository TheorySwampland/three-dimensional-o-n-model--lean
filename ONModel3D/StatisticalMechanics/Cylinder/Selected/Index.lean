module

public import ONModel3D.StatisticalMechanics.Cylinder.Selected.Estimate
public import ONModel3D.StatisticalMechanics.Cylinder.Typical.Deviation
import Mathlib.Tactic

/-! The filter of rectangular tori with bounded aspect ratio. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Selected

open Filter MeasureTheory
open High (Torus)
open PhaseDiagram
open QuantumFieldTheory.SpinField.Critical
open scoped Topology InnerProductSpace

variable {N L a b d : ℕ+} {β ρ m δ h ε : ℝ}

structure Rect (P : ℕ) where
  L : ℕ+
  a : ℕ+
  b : ℕ+
  d : ℕ+
  size : Size P L a b d

namespace Rect

variable {P : ℕ}

abbrev T (i : Rect P) := Torus i.a i.b i.d

abbrev p (i : Rect P) : Site →+ i.T := High.box i.a i.b i.d

def large (P : ℕ) := comap (fun i : Rect P => i.L) atTop

theorem width : Tendsto (fun i : Rect P => i.L.val) (large P) atTop := by
  have h : Tendsto PNat.val atTop atTop := by
    apply tendsto_atTop.mpr
    intro n
    filter_upwards [eventually_ge_atTop (⟨n+1, by omega⟩ : ℕ+)] with L hL
    exact (Nat.le_succ n).trans hL
  exact h.comp tendsto_comap

theorem injective (S : Finset Site) :
    ∀ᶠ i : Rect P in large P, Set.InjOn i.p (S : Set Site) :=
  eventual_inj (A := Rect.a) (B := Rect.b) (D := Rect.d)
    (tendsto_atTop_mono (fun i => i.size.la) width)
    (tendsto_atTop_mono (fun i => i.size.lb) width)
    (tendsto_atTop_mono (fun i => i.size.ld) width) S

open Typical (fluctuation)

theorem fluctuation_limit :
    Tendsto (fun i : Rect P => i.L.val * fluctuation i.T 0) (large P) (𝓝 0) := by
  have hz : Tendsto (fun i : Rect P => |(0:ℝ)| / i.L.val) (large P) (𝓝 0) := by
    simp only [abs_zero, zero_div]
    exact tendsto_const_nhds
  refine squeeze_zero' (.of_forall fun _ => mul_nonneg (Nat.cast_nonneg _)
    (Typical.fluctuation_nonneg _ _)) (.of_forall fun i => ?_)
    (Typical.fluctuation_limit (L := Rect.L) (s := fun _ => 0) 1 width hz)
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  apply Real.sqrt_le_sqrt
  apply div_le_div_of_nonneg_left (by positivity) (by positivity)
  simp only [T, Torus, Cylinder.Periodic.T, Fintype.card_prod, ZMod.card, one_mul]
  exact Nat.cast_le.mpr (Nat.mul_le_mul i.size.la (Nat.mul_le_mul i.size.lb i.size.ld))

end Rect

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Selected
end
