module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Trial.Thin.Extension
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Trial.Thin.Window

/-! Enlarging the table preserves each required row and column bound. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Trial.Thin

open Finset Reference StatisticalMechanics
open Recovery.Letter (Word)
open Reflect (slice partialField windowField)
open Reflect.Trial (Admissible payment payment_mono)
open Meet.Reading (project fiber)
open scoped Classical

variable {X W : Type} [Fintype X]

theorem payment_rows [DecidableEq W] (ζ : X → X → ℝ) (f : X → W) (w : W) :
    (∑ u with f u = w, ∑ v, ζ u v) = payment ζ (fun u _ => if f u = w then 1 else 0) := by
  rw [sum_filter,payment]
  refine sum_congr rfl fun u _ => ?_
  by_cases he : f u = w <;> simp only [he,ite_true,ite_false,mul_one,mul_zero,sum_const_zero]

variable {A : Type} [Fintype A] [MeasurableSpace A] {p : Letters A}
    {R N r n m l : ℕ} {i : Site} {D : ℝ} {ξ : Word A R → Word A R → ℝ}

variable [Nonempty A] [MeasurableSingletonClass A]

theorem smaller_row (hh : Homogeneous p) (hξ : Admissible p m r n D ξ)
    (hl : l ≤ m) (hn : n+m ≤ R) (hi : i ∈ box n) (y : Word A l) :
    payment ξ (fun x _ => if slice i l x = y then 1 else 0) ≤ D * entries p (box l) y := by
  let F := fun x : Word A R => if slice i l x = y then (1:ℝ) else 0
  have hF (x) : 0 ≤ F x := ite_nonneg zero_le_one le_rfl
  have he (x z : Word A R) (h : ∀ j ∈ move i (box m), Carrier.extend x j = Carrier.extend z j) :
      F x = F z := by simp only [F,slice_short hl h]
  refine (hξ.left hh hi (inside hn hi) hF he).trans_eq ?_
  simp only [F,mul_ite,mul_one,mul_zero,← sum_filter]
  rw [Reflect.slice_mass hh (inside (show n+l ≤ R by omega) hi)]

theorem inflate_near (hp : ∀ S x, 0 < entries p S x) (hh : Homogeneous p)
    (h : box R ⊆ box N) (hξ : Admissible p m r n D ξ)
    (hl : l ≤ m) (hn : n+m ≤ R) (hi : i ∈ box n) (y : Word A l) :
    ∑ u with slice i l u = y, ∑ v, inflate p h ξ u v ≤ D * entries p (box l) y := by
  rw [payment_rows (inflate p h ξ) (slice i l) y]
  have ht : n+l ≤ R := by omega
  rw [inflate_left hp h ξ _ (fun x => if slice i l x = y then 1 else 0)
    (fun x v => by rw [plug_slice h ht hi])]
  exact smaller_row hh hξ hl hn hi y

theorem outer_row {ζ : Word A N → Word A N → ℝ} (hh : Homogeneous p)
    (ho : ∀ u v, ζ u v ≠ 0 → ∀ j ∉ box r, Carrier.extend u j = Carrier.extend v j)
    (hc : ∀ v, ∑ u, ζ u v ≤ D * entries p (box N) v)
    (hn : r+l ≤ n) (hi : i ∉ box n) (hwin : move i (box l) ⊆ box N) (y : Word A l) :
    ∑ u with slice i l u = y, ∑ v, ζ u v ≤ D * entries p (box l) y := by
  have he : (∑ u with slice i l u = y, ∑ v, ζ u v) =
      ∑ v with slice i l v = y, ∑ u, ζ u v := by
    rw [payment_rows ζ (slice i l) y,payment,sum_comm,sum_filter]
    refine sum_congr rfl fun v _ => ?_
    have hv : (if slice i l v = y then ∑ u, ζ u v else 0) =
        ∑ u, ζ u v * (if slice i l v = y then 1 else 0) := by
      by_cases he : slice i l v = y <;> simp only [he,ite_true,ite_false,mul_one,mul_zero,sum_const_zero]
    rw [hv]
    refine sum_congr rfl fun u _ => ?_
    by_cases hu : ζ u v = 0
    · rw [hu,zero_mul,zero_mul]
    rw [slice_congr (fun j hj => ho u v hu j (separated hn hi hj))]
  rw [he]
  refine (sum_le_sum fun v _ => hc v).trans_eq ?_
  rw [← mul_sum,Reflect.slice_mass hh hwin y]

theorem inflate_admissible (hp : ∀ S x, 0 < entries p S x) (hh : Homogeneous p)
    (h : box R ⊆ box N) (hξ : Admissible p m r n D ξ)
    {r' n' : ℕ} (hr : r ≤ r') (hl : l ≤ m) (hn : n+m ≤ R)
    (ht : r+l ≤ n) (hb : n'+l ≤ N) : Admissible p l r' n' D (inflate p h ξ) := by
  have ho := inflate_outer p h hξ.outer
  have hc := inflate_column hp h hξ.column
  refine ⟨inflate_nonneg hp h hξ.nonneg,?_,hc,?_⟩
  · exact fun u v hu j hj => ho u v hu j fun hm => hj (Critical.Cut.box_subset hr hm)
  intro i hi y
  by_cases he : i ∈ box n
  · exact inflate_near hp hh h hξ hl hn he y
  exact outer_row hh ho hc ht he (inside hb hi) y

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Trial.Thin
end
