module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Entry.Transport
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Redraw.Label.Transfer
import Mathlib.Tactic.Linarith

/-! Strong convergence of the joint test and persistence of a strict
total error bound on a fixed probability space. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Entry

open Filter MeasureTheory Recovery.Separation.Transfer
open Recovery.Plane (ProjectionTransport)
open Redraw (flag)
open scoped Topology

variable {Ω : Type*} {U V : MeasurableSpace Ω} [m : MeasurableSpace Ω] {ν : Measure Ω} [IsFiniteMeasure ν]
    {I J K L : Type*} [DecidableEq I] [DecidableEq J]

def both (a : Ω → I) (b : Ω → J) (i : I × J) (x : Ω) :=
  flag i.1 (a x) * flag i.2 (b x)

private theorem mem_both {a : Ω → I} {b : Ω → J} {i : I × J}
    (ha : MemLp (fun x => flag i.1 (a x)) 2 ν) (hb : MemLp (fun x => flag i.2 (b x)) 2 ν) :
    MemLp (both a b i) 2 ν := by
  refine MemLp.of_bound (ha.aestronglyMeasurable.mul hb.aestronglyMeasurable) 1
    (Eventually.of_forall fun x => ?_)
  unfold both flag
  split_ifs <;> norm_num

theorem square_both {a : Ω → I} {b : Ω → J} {P : ℕ → Ω → I} {Q : ℕ → Ω → J}
    (ha : ∀ i, Square ν (fun n x => flag i (P n x)) (fun x => flag i (a x)))
    (hb : ∀ i, Square ν (fun n x => flag i (Q n x)) (fun x => flag i (b x))) (i : I × J) :
    Square ν (fun n => both (P n) (Q n) i) (both a b i) := by
  refine ⟨mem_both (ha i.1).fixed (hb i.2).fixed,
    fun n => mem_both ((ha i.1).varying n) ((hb i.2).varying n),?_⟩
  refine (((ha i.1).product (hb i.2)).2).congr' (Eventually.of_forall fun n => ?_)
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [both, flag]
  split_ifs <;> norm_num

private theorem eventually_sum {α : Type*} [Fintype α] {F : ℕ → α → ℝ} {f : α → ℝ}
    (h : ∀ i ε, f i < ε → ∀ᶠ n in atTop, F n i < ε) (ε : ℝ) (he : ∑ i, f i < ε) :
    ∀ᶠ n in atTop, ∑ i, F n i < ε := by
  let d := (ε - ∑ i, f i) / (Fintype.card α + 1 : ℝ)
  have hc : 0 < (Fintype.card α + 1 : ℝ) := by positivity
  have hd : 0 < d := div_pos (sub_pos.mpr he) hc
  have h' (i : α) := h i (f i + d) (lt_add_of_pos_right _ hd)
  filter_upwards [eventually_all.mpr h'] with n hn
  refine (Finset.sum_le_sum fun i _ => (hn i).le).trans_lt ?_
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have ht : (Fintype.card α + 1 : ℝ) * d = ε - ∑ i, f i := mul_div_cancel₀ _ hc.ne'
  linarith only [hd,ht]

variable {D R : ℕ → MeasurableSpace Ω}
    [Fintype I] [Fintype K] [Fintype L] [DecidableEq K] [DecidableEq L]
    [MeasurableSpace K] [MeasurableSpace L] [MeasurableSingletonClass K] [MeasurableSingletonClass L]

omit [DecidableEq I] in
theorem retain {a : Ω → K} {b : Ω → L} {A : ℕ → Ω → K} {B : ℕ → Ω → L}
    {P : ℕ → I → Ω → ℝ} {X : I → Ω → ℝ}
    (hd : ProjectionTransport ν ν ν (fun _ => id) id D U)
    (hr : ProjectionTransport ν ν ν (fun _ => id) id R V)
    (hp : ∀ i, Square ν (fun n => P n i) (X i)) (hma : Measurable a) (hmb : Measurable b)
    (ha : ∀ i, Square ν (fun n x => flag i (A n x)) (fun x => flag i (a x)))
    (hb : ∀ j, Square ν (fun n x => flag j (B n x)) (fun x => flag j (b x)))
    (g : K × L → I → I → ℝ) {ε : ℝ}
    (hg : (∑ i, ∑ j, ∫ x, |reading U V ν (X i) (X j) x - g (a x,b x) i j| ∂ν) < ε) :
    ∀ᶠ n in atTop, (∑ i, ∑ j, ∫ x,
      |reading (D n) (R n) ν (P n i) (P n j) x - g (A n x,B n x) i j| ∂ν) < ε := by
  refine eventually_sum (fun i => eventually_sum (fun j r h => ?_)) _ hg
  have hs : Square ν (fun n => reading (D n) (R n) ν (P n i) (P n j))
      (reading U V ν (X i) (X j)) :=
    transport (P := fun n => P n i) (Q := fun n => P n j) hd hr
      (hp i).fixed (hp j).fixed (hp i).varying (hp j).varying (hp i) (hp j)
  let f (p : K × L) := g p i j
  have hI : Integrable (fun x => f (a x,b x)) ν := by
    refine Integrable.of_bound ((measurable_of_countable f).comp (hma.prodMk hmb)).aestronglyMeasurable
      (∑ p, ‖f p‖) (Eventually.of_forall fun x => ?_)
    exact Finset.single_le_sum (fun p _ => norm_nonneg (f p)) (Finset.mem_univ _)
  exact Redraw.eventually_label_error hs ha hb f ((hs.fixed.integrable one_le_two).sub hI) h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Entry
end
