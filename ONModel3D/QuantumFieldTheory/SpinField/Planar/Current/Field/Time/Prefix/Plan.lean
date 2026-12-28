module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak.Stop.Demand
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak.Stop.Recursion
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Prefix.Functional

/-! Stop a path at an arrival, before seeing either the next stay or
the terminal decision. The budget test is made with the current
radius table and a deterministic upper bound on the number of steps. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Prefix

open MeasureTheory NonGaussian NonGaussian.Bridge
open Scaling.Thermal.Length.Weak
open scoped ENNReal Classical

variable {I E : Type}

structure Point (I : Type) where
  word : List I
  vertex : I
  table : I → ℝ

instance : MeasurableSpace (Point I) where
  MeasurableSet' s := ∀ u y, MeasurableSet {r | (⟨u,y,r⟩ : Point I) ∈ s}
  measurableSet_empty := fun _ _ => MeasurableSet.empty
  measurableSet_compl := fun _ h u y => (h u y).compl
  measurableSet_iUnion := fun f h u y => by
    have he : {r | (⟨u,y,r⟩ : Point I) ∈ ⋃ n, f n} =
        ⋃ n, {r | (⟨u,y,r⟩ : Point I) ∈ f n} := by ext; simp
    rw [he]
    exact MeasurableSet.iUnion fun n => h n u y

theorem point_measurable (u : List I) (y : I) :
    Measurable (fun r => (⟨u,y,r⟩ : Point I)) := fun _ h => h u y

theorem table_measurable : Measurable (Point.table (I := I)) := fun _ h _ _ => h

theorem measurable_point {Ω : Type} [MeasurableSpace Ω] {f : Point I → Ω}
    (hf : ∀ u y, Measurable fun r => f ⟨u,y,r⟩) : Measurable f :=
  fun _ h u y => hf u y h

abbrev Process (I : Type) := List I → I → (I → ℝ) → ℝ≥0∞

def sample (f : Point I → ℝ≥0∞) : Process I := fun u y r => f ⟨u,y,r⟩

def adapted (F : Process I) : Prop := ∀ u y, Measurable (F u y)

theorem sample_adapted {f : Point I → ℝ≥0∞} (hf : Measurable f) : adapted (sample f) :=
  fun u y => hf.comp (point_measurable u y)

structure Plan (I : Type) where
  test : (I → ℝ) → ℝ
  measurable : Measurable test
  decreasing : Antitone test
  limit : ℝ
  depth : ℕ

namespace Plan

variable (B : Plan I)

def live (u : List I) (r : I → ℝ) := u.length < B.depth ∧ B.test r ≤ B.limit

def before (F : Process I) : Process I := fun u y r => if B.live u r then F u y r else 0

def after (F : Process I) : Process I := fun u y r => if B.live u r then 0 else F u y r

theorem live_measurable (u : List I) : MeasurableSet {r | B.live u r} :=
  (MeasurableSet.const _).inter (measurableSet_le B.measurable measurable_const)

theorem before_adapted {F : Process I} (hf : adapted F) : adapted (B.before F) :=
  fun u y => Measurable.ite (B.live_measurable u) (hf u y) measurable_const

theorem after_adapted {F : Process I} (hf : adapted F) : adapted (B.after F) :=
  fun u y => Measurable.ite (B.live_measurable u) measurable_const (hf u y)

theorem parent {u : List I} {y : I} {r s : I → ℝ}
    (h : B.live (u ++ [y]) s) (he : s ≤ r) : B.live u r := by
  have hl := h.1
  rw [List.length_append,List.length_singleton] at hl
  exact ⟨by omega,(B.decreasing he).trans h.2⟩

theorem split (F : Process I) (u : List I) (y : I) (r : I → ℝ) :
    B.before F u y r + B.after F u y r = F u y r := by
  unfold before after
  split <;> simp

end Plan

variable [Fintype I] [Fintype E] [DecidableEq I] (G : Bridge.Graph I E)

def advance (F : Process I) : Process I :=
  fun u y r => Stop.nextStep G y r (F (u ++ [y]))

theorem advance_adapted {F : Process I} (hf : adapted F) : adapted (advance G F) :=
  fun _u y => Finset.measurable_sum _ fun j _ => Choose.arrival_measurable G y j [y] (hf _ _)

theorem advance_mono {F H : Process I} (u : List I) (y : I) {r : I → ℝ} (hr : 0 ≤ r)
    (h : ∀ j s, 0 ≤ s → s ≤ r → F (u ++ [y]) j s ≤ H (u ++ [y]) j s) :
    advance G F u y r ≤ advance G H u y r :=
  Finset.sum_le_sum fun j _ => arrival_mono G hr fun t ht he _ => h j (t 0) ht he

theorem advance_add {F H : Process I} (hf : adapted F) (hh : adapted H) :
    advance G (fun u y r => F u y r + H u y r) =
      fun u y r => advance G F u y r + advance G H u y r := by
  funext u y r
  unfold advance Stop.nextStep
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  let K (i : Bool) (s : History I) :=
    if i then F (u ++ [y]) j (s 0) else H (u ++ [y]) j (s 0)
  have hk (i : Bool) : Measurable (K i) := by
    cases i
    · exact (hh _ _).comp (measurable_pi_apply 0)
    exact (hf _ _).comp (measurable_pi_apply 0)
  simpa only [Fintype.sum_bool,K,ite_true,Bool.false_eq_true,ite_false] using
    arrival_sum G Finset.univ r y j [y] hk

theorem advance_scale (c : ℝ≥0∞) {F : Process I} (hf : adapted F) :
    advance G (fun u y r => c * F u y r) = fun u y r => c * advance G F u y r := by
  funext u y r
  unfold advance Stop.nextStep
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => arrival_const_mul G _ _ _ _ c
    ((hf _ _).comp (measurable_pi_apply 0))

theorem advance_series {α : Type} [Countable α] {F : α → Process I}
    (hf : ∀ i, adapted (F i)) :
    advance G (fun u y r => ∑' i, F i u y r) =
      fun u y r => ∑' i, advance G (F i) u y r := by
  funext u y r
  unfold advance Stop.nextStep
  rw [Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable)]
  exact Finset.sum_congr rfl fun _ _ =>
    arrival_tsum G _ _ _ _ (fun i => (hf i _ _).comp (measurable_pi_apply 0))

theorem advance_zero :
    advance G (fun _ _ _ => 0) = fun _ _ _ => 0 := by
  simpa only [zero_mul] using advance_scale G 0 (F := fun _ _ _ => 0) (fun _ _ => measurable_const)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Prefix
end
