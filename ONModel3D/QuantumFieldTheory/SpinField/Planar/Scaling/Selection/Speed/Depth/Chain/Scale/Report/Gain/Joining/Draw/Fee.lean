module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Draw.Fine
import Mathlib.Tactic.Ring

/-! Subtract the fees on a pair of records. All shared
disclosures disappear identically. The only local likelihoods
remaining are those used to generate the first record. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Draw

open Finset Filter Reference
open Recovery.Letter (Word)
open UniqueCFT.Report (Law)
open Carrier.Balance
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Trial (Joint)
open scoped Classical
open Critical (mem_box_norm)
open Critical.Cut (box_subset)
open Stress.Fixed.Construction.Mesh.Root
open Recovery.Layer.Band
open Recovery.Layer.Band.Tree (combine)
open Reflect (slice partialField windowField)
open Real (log)

variable {Ω Θ U V C E : Type} {s m R R' p l L L' n : ℕ}
    {W : Tape Ω Θ U V C E s m R} {t : Θ}
variable {H a d : ℕ} {f : Task s R → ℕ} {r : Sequence s R n}
    {i : Site} {x z : Ω} {e : Task s R}

theorem Sequence.sum (r : Sequence s R n) (g : Task s R → ℝ) (hg : ∀ e, r.shared e → g e = 0) :
    ∑ i : Cell R, ∑ j : Fin s, g (j,i) = ∑ k, g (r.task k) := by
  rw [sum_comm,← Fintype.sum_prod_type g]
  refine (sum_subset (subset_univ (univ.image r.task)) (f := g) ?_).symm.trans ?_
  · intro e _ he
    exact hg e fun i hi => (he (mem_image.mpr ⟨i,mem_univ _,hi⟩)).elim
  exact sum_image r.injective.injOn

private theorem sum_cells {k : ℕ} (hk : box k ⊆ box (8*R))
    (f : Site → ℝ) (g : Cell R → ℝ)
    (he : ∀ i : Cell R, i.val ∈ box k → f i.val = g i)
    (hz : ∀ i : Cell R, i.val ∉ box k → g i = 0) : ∑ i ∈ box k, f i = ∑ i, g i := by
  calc
    _ = ∑ i ∈ box (8*R), if i ∈ box k then f i else 0 := by
      rw [← sum_filter,show (box (8*R)).filter (· ∈ box k) = box k by
        ext i
        exact mem_filter.trans ⟨fun h => h.2,fun hi => ⟨hk hi,hi⟩⟩]
    _ = _ := by
      rw [← sum_coe_sort]
      refine sum_congr rfl fun i _ => ?_
      by_cases hi : i.val ∈ box k
      · exact (ite_eq_left hi).trans (he i hi)
      exact (ite_eq_right hi).trans (hz i hi).symm

namespace Schedule

variable [Fintype Ω] [Fintype Θ] [Nonempty U] [Nonempty V] [MeasurableSpace U] [MeasurableSpace V]
    {J : Joint Ω Θ U V R' R} {u : Letters U} {v : Letters V}
    {F : ∀ k, Word U k → ℝ} {κ D : ℝ}
variable {a' : ℕ} (h : Schedule W p l t H f r)
    (hw : W.Presents J u v F p l L' L κ D)
    (g : Fits m l H d L' L a' a R' R) (hz : Coupled r W x z)

include h hw g hz

theorem fees :
    ∑ i ∈ box (3*R+2*L), (J.A t i x - J.A t i z) =
      (windowField F (3*L') (3*R'+2*L') (J.X x) -
        windowField F (3*L') (3*R'+2*L') (J.X z)) +
      ((∑ i, W.logK (W.cell i x)) - (∑ i, W.logK (W.cell i z)) -
        ∑ j, (log (W.rate J p l t (r.task j) x)-log (W.rate J p l t (r.task j) z))) := by
  have hr : H*l+l ≤ R := by have hp := g.path; have ha := g.wide; omega
  let q (e : Task s R) := log (W.rate J p l t e x) - log (W.rate J p l t e z)
  let b (i : Site) := Tape.block J m F L' i x-Tape.block J m F L' i z
  let c (i : Cell R) := W.logK (W.cell i x)-W.logK (W.cell i z) - ∑ j, q (j,i)
  have hq (e) (he : r.shared e) : q e = 0 := by
    unfold q
    rw [h.shared_rate J hr hz he,sub_self]
  have hc : ∑ i ∈ box (3*R+2*L), (J.A t i x - J.A t i z - b i) = ∑ i, c i := by
    refine sum_cells g.interior _ _ ?_ ?_
    · intro i hi
      rw [hw.reading t i hi,hw.reading t i hi]
      unfold c q b Tape.fee
      rw [sum_sub_distrib]
      ring
    intro i hi
    have hi' : i.val ∉ box (3*R) := fun he => hi (box_subset (by omega) he)
    unfold c
    rw [h.shared_cell hw.complete hz i hi',sub_self,
      sum_eq_zero (fun j _ => hq _ (h.shared_of_far (j,i) hi')),sub_self]
  have he : ∑ i ∈ box (3*R+2*L), b i =
      windowField F (3*L') (3*R'+2*L') (J.X x) -
      windowField F (3*L') (3*R'+2*L') (J.X z) := h.increment hw g hz
  unfold c at hc
  have hc' : ∑ i, (W.logK (W.cell i x)-W.logK (W.cell i z)-∑ j, q (j,i)) =
      (∑ i, W.logK (W.cell i x)) - (∑ i, W.logK (W.cell i z)) - ∑ j, q (r.task j) := by
    rw [sum_sub_distrib,sum_sub_distrib,r.sum q hq]
  rw [sum_sub_distrib,he,hc'] at hc
  exact sub_eq_iff_eq_add'.mp hc

end Schedule

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Draw
end
