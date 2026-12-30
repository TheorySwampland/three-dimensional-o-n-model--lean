module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Quadratic.Sharp
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Quadratic.Summable
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Energy.Change
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Correction.Operator

/-! Finite sums of clipped layers give bounded words. The discarded
tail and the errors of the individual layers are paid separately. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Balance

open Finset MeasureTheory Reference UniqueCFT.Report
open Meet.Taylor (table logChange)
open Meet.Reading (Hilbert project)
open Recovery.Letter (Word)
open Real (exp)
open scoped Classical

variable {P : Precision} {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {p q : Letters A} {hp : ∀ S x, 0 < entries p S x} {hq : ∀ S x, 0 < entries q S x}
    {i j n k r N : ℕ} {V : Finset Site} {d D : ℝ}

open Feedback (summed)
open Tier (Slim lo)
open Filter
open scoped Topology
variable {f g : ∀ r, Word A r → ℝ} {X Y Z : Hilbert p}

def partialWord (f : ∀ r, Word A r → ℝ) (s : ℕ) (x : Word A s) :=
  ∑ j : ↥(range (s+1)), f j.val (project
    (Critical.Cut.box_subset (Nat.lt_succ_iff.mp (mem_range.mp j.property))) x)

def trimLayer (P : Precision) (f : ∀ r, Word A r → ℝ) (r : ℕ) (x : Word A r) :=
  Spin.cut (P.H^2) (f r x)

theorem partial_expand (p : Letters A) (f : ∀ r, Word A r → ℝ) (s : ℕ) :
    (Hilbert.tests p).expand (box s) (partialWord f s) =
      ∑ j ∈ range (s+1), (Hilbert.tests p).expand (box j) (f j) := by
  let t := range (s+1)
  let g (j : ↥t) := f j.val ∘ project
    (Critical.Cut.box_subset (Nat.lt_succ_iff.mp (mem_range.mp j.property)))
  have he : partialWord f s = ∑ j : ↥t, g j := by
    funext x
    rw [Finset.sum_apply]
    rfl
  rw [he,← Meet.Correction.expand_apply,map_sum]
  refine Eq.trans ?_ (sum_attach t (fun j => (Hilbert.tests p).expand (box j) (f j)))
  refine sum_congr rfl fun j _ => ?_
  rw [Meet.Correction.expand_apply]
  exact ((Hilbert.tests p).expand_refine
    (Critical.Cut.box_subset (Nat.lt_succ_iff.mp (mem_range.mp j.property))) (f j.val)).symm

omit [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] in
theorem partial_bound {s : ℕ} (P : Precision) (hs : ((s+1:ℕ):ℝ) ≤ P.H)
    (f : ∀ r, Word A r → ℝ) (x : Word A s) : |partialWord (trimLayer P f) s x| ≤ P.H^3 := by
  refine P.sum_bound (n := 2) univ ?_ fun j _ => Spin.cut_bound (P.pow_pos _).le _
  simpa only [card_univ,Fintype.card_coe,card_range] using hs

theorem partial_approx {s : ℕ} (hp : ∀ S x, 0 < entries p S x)
    (hk : 2 ≤ k) (hd : 0 < d) (hD : D ≤ P.H^i) (hf : Decays p k d D f)
    (hs : ((s+1:ℕ):ℝ) ≤ P.H) (he : exp (-(d*s)) ≤ P.E)
    (h : ∀ r ≤ s, Moment (table p hp (box r)) k (P.err j) (fun y => f r y - g r y)) :
    NormLE p k (P.err (max i (j+1)+1))
      (summed p f - (Hilbert.tests p).expand (box s) (partialWord g s)) := by
  have hk' : 1 ≤ k := by omega
  have ht := (layers_tail hk hd hf (s+1)).mono (M := P.err i) (mul_le_mul hD
    ((Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left
      (Nat.cast_le.mpr (Nat.le_succ s)) hd.le))).trans he)
    (Real.exp_pos _).le (P.pow_pos _).le)
  let R := fun r => (Hilbert.tests p).expand (box r) (f r) - (Hilbert.tests p).expand (box r) (g r)
  have hr (r : ℕ) (hr : r ∈ range (s+1)) : NormLE p k (P.err j) (R r) := by
    unfold R
    rw [(Hilbert.tests p).expand_sub]
    exact (h _ (Nat.lt_succ_iff.mp (mem_range.mp hr))).expand (by omega)
  have hb := (NormLE.sum _ hk' hr).mono (M := P.err (j+1)) (by
    rw [card_range,← P.err_next]
    exact mul_le_mul_of_nonneg_right hs (P.err_nonneg _))
  unfold R at hb
  rw [sum_sub_distrib] at hb
  rw [partial_expand]
  exact (ht.chain hb hk').mono (P.err_plus ..)

theorem layer_trim (hp : ∀ S x, 0 < entries p S x)
    (hd : 0 < d) (hD : D ≤ P.H) (hf : Decays p ((P.reserve+1)*k) d D f)
    (r : ℕ) (hk : 0 < k) :
    Moment (table p hp (box r)) k (P.err 1) (fun y => f r y - trimLayer P f r y) := by
  have hm : NormLE p ((P.reserve+1)*k) (P.H^1) ((Hilbert.tests p).expand (box r) (f r)) := by
    rw [pow_one]
    exact ⟨Transport.expand_memLp ..,(hf.column hd r).trans hD⟩
  exact (hm.word (Nat.mul_pos (Nat.succ_pos _) hk) hp).trim

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Balance
end
