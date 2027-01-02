module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Transition.Balance
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Shift.Scale.Bound
import Mathlib.Tactic.Positivity

/-! Bound the exact identity coefficientwise, retaining the three products that also involve lower orders. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Transition

open Finset
open PowerSeries (coeff)
open WordJet (Direction)
open scoped Classical

variable {Ω : Type} {k : ℕ}

def Small (k : ℕ) (D : ℝ) (z : Direction) : Prop := ∀ i ≤ k, |coeff i z| ≤ D

def cut (k : ℕ) (D E : ℝ) := ((k:ℝ)+1)*(D*E)

theorem Small.product {D E : ℝ} {x y : Direction}
    (hx : Small k D x) (hy : Small k E y) : |coeff k (x*y)| ≤ cut k D E := by
  rw [PowerSeries.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ (D*E) ?_).trans_eq ?_)
  · intro j hj
    rw [abs_mul]
    exact mul_le_mul (hx j (mem_range_succ_iff.mp hj)) (hy _ (Nat.sub_le ..))
      (abs_nonneg _) ((abs_nonneg _).trans (hx k le_rfl))
  simp only [cut,card_range,nsmul_eq_mul,Nat.cast_succ]

def cost (k : ℕ) (t p v g c h s a u f : ℝ) :=
  t+p+cut k v a+cut k g u+c+h+cut k s f

theorem bound {dt dp dv dg dc dh ds a v g : Direction}
    {T P V G C H S A U F : ℝ} (ht : |coeff k dt| ≤ T) (hp : |coeff k dp| ≤ P)
    (hv : Small k V dv) (hg : Small k G dg) (hc : |coeff k dc| ≤ C) (hh : |coeff k dh| ≤ H)
    (hs : Small k S ds) (ha : Small k A a) (hu : Small k U v) (hf : Small k F g) :
    |coeff k (bill dt dp dv dg dc dh ds a v g)| ≤ cost k T P V G C H S A U F := by
  simp only [bill,map_add,map_sub,cost]
  refine (abs_add_le ..).trans (add_le_add ?_ (hs.product hf))
  refine (abs_sub ..).trans (add_le_add ?_ hh)
  refine (abs_add_le ..).trans (add_le_add ?_ hc)
  refine (abs_add_le ..).trans (add_le_add ?_ (hg.product hu))
  refine (abs_add_le ..).trans (add_le_add ?_ (hv.product ha))
  exact (abs_sub ..).trans (add_le_add ht hp)

open Actual.Ancestor.Shift.Scale (Bounded Rapid constant)
open Meet (PositiveScale)
variable {l : Filter ℕ} {a T P V G C H S A U F : ℕ → ℝ}

theorem rapid_cut (ha : PositiveScale l a) (k : ℕ) (ht : Rapid l a T) (hp : Bounded l a P) :
    Rapid l a (fun s => cut k (T s) (P s)) :=
  (constant ha (show 0 ≤ (k:ℝ)+1 by positivity)).times (ht.mul hp)

theorem rapid (ha : PositiveScale l a) (k : ℕ)
    (ht : Rapid l a T) (hp : Rapid l a P) (hv : Rapid l a V) (hg : Rapid l a G)
    (hc : Rapid l a C) (hh : Rapid l a H) (hs : Rapid l a S)
    (hA : Bounded l a A) (hu : Bounded l a U) (hf : Bounded l a F) :
    Rapid l a (fun s => cost k (T s) (P s) (V s) (G s) (C s) (H s) (S s) (A s) (U s) (F s)) :=
  (((((ht.add hp ha).add (rapid_cut ha k hv hA) ha).add (rapid_cut ha k hg hu) ha).add hc ha).add
    hh ha).add (rapid_cut ha k hs hf) ha

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Transition
end
