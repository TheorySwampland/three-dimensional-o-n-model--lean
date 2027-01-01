module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith

/-! A Borel choice of approximate upper-limit indices. Only pointwise boundedness of the sampled sequence is needed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator

open Filter MeasureTheory
open scoped Topology Classical
variable {X : Type} [MeasurableSpace X]

theorem sampled {f : ℕ → X → ℝ} (hf : ∀ n, Measurable (f n))
    {j : X → ℕ} (hj : Measurable j) : Measurable fun x => f (j x) x := by
  have h : Measurable (fun p : X × ℕ => f p.2 p.1) :=
    measurable_from_prod_countable_left fun n => hf n
  exact h.comp (measurable_id.prodMk hj)

theorem extract_one {f : ℕ → X → ℝ} (hf : ∀ n, Measurable (f n))
    (hb : ∀ x, ∃ C : ℝ, ∀ n, |f n x| ≤ C) :
    ∃ (a : ℕ → X → ℕ) (b : X → ℝ), (∀ n, Measurable (a n)) ∧ Measurable b ∧
      (∀ n x, n ≤ a n x) ∧ ∀ x, Tendsto (fun n => f (a n x) x) atTop (𝓝 (b x)) := by
  let b := fun x => limsup (fun n => f n x) atTop
  have hm : Measurable b := Measurable.limsup hf
  let δ := fun n : ℕ => 1 / ((n:ℝ)+1)
  let P := fun (n : ℕ) (x : X) k => n ≤ k ∧ dist (f k x) (b x) < δ n
  have hs (n : ℕ) (x : X) : ∃ k, P n x k := by
    obtain ⟨C,hC⟩ := hb x
    have hl : atTop.IsBoundedUnder (· ≥ ·) (fun n => f n x) :=
      isBoundedUnder_of_eventually_ge (a := -C) (.of_forall fun n => (abs_le.mp (hC n)).1)
    have hu : atTop.IsBoundedUnder (· ≤ ·) (fun n => f n x) :=
      isBoundedUnder_of_eventually_le (a := C) (.of_forall fun n => (abs_le.mp (hC n)).2)
    have hd : 0 < δ n := Nat.one_div_pos_of_nat
    have h₁ := frequently_lt_of_lt_limsup hl.isCoboundedUnder_le (sub_lt_self (b x) hd)
    have h₂ := eventually_lt_of_limsup_lt (lt_add_of_pos_right (b x) hd) hu
    obtain ⟨k,hk,hk',hn⟩ := (h₁.and_eventually (h₂.and (eventually_ge_atTop n))).exists
    refine ⟨k,hn,?_⟩
    rw [Real.dist_eq,abs_lt]
    constructor <;> linarith only [hk,hk']
  refine ⟨fun n x => Nat.find (hs n x),b,fun n => measurable_find (hs n) (fun k => ?_),
    hm,fun n x => (Nat.find_spec (hs n x)).1,fun x => Metric.tendsto_nhds.mpr fun ε hε => ?_⟩
  · exact (MeasurableSet.const _).inter (measurableSet_lt ((hf k).dist hm) measurable_const)
  filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually_lt_const hε] with n hn
  exact (Nat.find_spec (hs n x)).2.trans hn

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator
end
