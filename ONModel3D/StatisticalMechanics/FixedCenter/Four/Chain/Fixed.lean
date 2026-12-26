module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Chain.Definition

/-! At fixed signed currents the extra pairs of opposite arrows are
independent summation variables. This also allows zero couplings. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Chain

open Finset MeasureTheory PhaseDiagram
open Leaf (Side corner)
open Five.Angular (Flow)
open Large.Plane (tablePartition)
open scoped Classical

variable {V E : Type} {m : ℕ}

def fill (a : E → ℤ) (r : E → ℕ) : Flow E :=
  fun i => (if i.2 then a i.1 else -a i.1).toNat + r i.1

theorem net_fill (a : E → ℤ) (r : E → ℕ) : Arrow.net (fill a r) = a := by
  funext i
  simp only [Arrow.net, fill, Bool.false_eq_true, ↓reduceIte]
  omega

theorem fill_injective (a : E → ℤ) : Function.Injective (fill a) := by
  intro r s h
  funext i
  exact Nat.add_left_cancel (congrFun h (i,true))

theorem range_fill (a : E → ℤ) (n : Flow E) :
    n ∈ Set.range (fill a) ↔ Arrow.net n = a := by
  constructor
  · rintro ⟨r, rfl⟩
    exact net_fill _ _
  · rintro rfl
    refine ⟨fun i => min (n (i,true)) (n (i,false)), ?_⟩
    funext i
    rcases i with ⟨i, _ | _⟩ <;>
      simp only [fill, Arrow.net, Bool.false_eq_true, ↓reduceIte] <;> omega

variable [Fintype E]

theorem weight_fill (c : E → ℝ) (a : E → ℤ) (r : E → ℕ) :
    XY.Current.weight (XY.Current.rate c) (fill a r) =
      ∏ i, Bessel.term (c i) (a i).natAbs (r i) := by
  rw [XY.Current.weight, Fintype.prod_prod_type]
  refine prod_congr rfl fun i _ => ?_
  simp only [Fintype.prod_bool, fill, XY.Current.rate, Bool.false_eq_true, ↓reduceIte,
    Bessel.term]
  rcases le_total 0 (a i) with hi | hi
  · rw [show (a i).toNat = (a i).natAbs by omega, show (-a i).toNat = 0 by omega, zero_add]
  · rw [show (-a i).toNat = (a i).natAbs by omega, show (a i).toNat = 0 by omega,
      zero_add, mul_comm]

theorem hasSum_fixed (c : E → ℝ) (a : E → ℤ) :
    HasSum (fun n : Flow E =>
      if Arrow.net n = a then XY.Current.weight (XY.Current.rate c) n else 0)
      (∏ i, Bessel.I (c i) (a i).natAbs) := by
  refine ((fill_injective a).hasSum_iff ?_).mp ?_
  · exact fun n hn => ite_eq_right (mt (range_fill a n).mpr hn)
  have hs := (XY.Current.product_series E _ _ (fun i => Bessel.hasSum_I (c i) (a i).natAbs)
    (fun i => (Bessel.summable_term _ _).norm)).1
  exact hs.congr_fun fun r => by
    simp only [Function.comp_apply, net_fill, ↓reduceIte, weight_fill]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Chain
end
