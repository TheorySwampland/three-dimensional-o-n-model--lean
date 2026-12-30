module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Trial.Thin.Fill

/-! Every changed local potential is accounted for inside the original summation box. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Trial.Thin

open Finset Reference StatisticalMechanics
open Recovery.Letter (Word)
open Reflect (slice partialField windowField)
open Reflect.Trial (Admissible payment payment_mono)
open Meet.Reading (project fiber)
open scoped Classical

variable {A : Type} {R N r n m l : ℕ} {i : Site}

theorem inside (hn : n+m ≤ R) (hi : i ∈ box n) : move i (box m) ⊆ box R :=
  fun _ hj => Critical.Cut.box_subset hn (Carrier.translated_box_mem hi hj)

theorem separated {j : Site} (hn : r+m ≤ n) (hi : i ∉ box n) (hj : j ∈ move i (box m)) :
    j ∉ box r := by
  intro hr
  have hj' : j-i ∈ box m := (mem_move i (j-i)).mp (by rwa [add_sub_cancel])
  have hm : i-j ∈ box m := by
    rw [Critical.mem_box_norm,← norm_neg,neg_sub]
    exact Critical.mem_box_norm.mp hj'
  have hv := inside hn hr ((mem_move j (i-j)).mpr hm)
  rw [add_sub_cancel] at hv
  exact hi hv

variable [Nonempty A]

theorem slice_congr {x : Word A R} {z : Word A N}
    (he : ∀ j ∈ move i (box m), Carrier.extend x j = Carrier.extend z j) :
    slice i m x = slice i m z :=
  funext fun j => he _ ((mem_move i j.val).mpr j.property)

theorem slice_short (hl : l ≤ m) {x : Word A R} {z : Word A N}
    (he : ∀ j ∈ move i (box m), Carrier.extend x j = Carrier.extend z j) :
    slice i l x = slice i l z :=
  funext fun j => he _ ((mem_move i j.val).mpr (Critical.Cut.box_subset hl j.property))

theorem plug_slice (h : box R ⊆ box N) (hn : n+m ≤ R) (hi : i ∈ box n)
    (x : Word A R) (v : Word A N) : slice i m (plug x v) = slice i m x :=
  slice_congr fun _ hj => plug_in h x v (inside hn hi hj)

theorem partial_congr (f : ∀ k, Word A k → ℝ) (hl : l ≤ m) {x : Word A R} {z : Word A N}
    (he : ∀ j ∈ move i (box m), Carrier.extend x j = Carrier.extend z j) :
    partialField f l (Reference.shift i (Carrier.extend x)) =
    partialField f l (Reference.shift i (Carrier.extend z)) := by
  refine sum_congr rfl fun k hk => congrArg (f k) ?_
  exact slice_short ((Nat.lt_succ_iff.mp (mem_range.mp hk)).trans hl) he

theorem plug_window (h : box R ⊆ box N) (f : ∀ k, Word A k → ℝ)
    (hn : n+l ≤ R) (x : Word A R) (v : Word A N) :
    windowField f l n (plug x v) = windowField f l n x :=
  sum_congr rfl fun _ hi => partial_congr f le_rfl fun _ hj => plug_in h x v (inside hn hi hj)

theorem window_difference (h : box R ⊆ box N) (f : ∀ k, Word A k → ℝ) {n' : ℕ}
    (hn : n+l ≤ R) (hr : r+l ≤ n) (ht : n ≤ n') {x z : Word A R}
    (hx : ∀ j ∉ box r, Carrier.extend x j = Carrier.extend z j)
    {v : Word A N} (hv : project h v = z) :
    windowField f l n x - windowField f l n z =
    windowField f l n' (plug x v) - windowField f l n' v := by
  have he : windowField f l n v = windowField f l n z := by
    rw [← plug_window h f hn z v,← hv,plug_project h]
  rw [← plug_window h f hn x v,← he]
  unfold windowField
  rw [← sum_sub_distrib,← sum_sub_distrib]
  exact sum_subset (Critical.Cut.box_subset ht) fun _ _ hi => sub_eq_zero.mpr
    (partial_congr f le_rfl fun j hj => plug_match h hx hv j (separated hr hi hj))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Trial.Thin
end
