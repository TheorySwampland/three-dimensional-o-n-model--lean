module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Symbol
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Lift
import Mathlib.Analysis.Normed.Operator.CompleteCodomain

/-! Apply an analytic function to countably many quantities without weight.
All widths are treated at once, near a table whose values do not depend on
the width. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow

open MeasureTheory Set Filter
open scoped Topology

variable {I J : Type*} [MeasurableSpace I] [MeasurableSpace J] [Countable I] [Countable J]
    [DiscreteMeasurableSpace I] [DiscreteMeasurableSpace J]

open scoped Classical in
/-- A bounded function on a discrete set as a table. An unbounded function
is replaced by zero. -/
def bounded (f : I → ℝ) : Table.Map I :=
  if h : ∃ C, ∀ i, ‖f i‖ ≤ C then Table.ofBound f .of_discrete h.choose h.choose_spec else 0

omit [Countable I] in
theorem bounded_apply {f : I → ℝ} (h : ∃ C, ∀ i, ‖f i‖ ≤ C) (i : I) : bounded f i = f i := by
  rw [bounded,dite_eq_left h]
  rfl

omit [Countable I] in
theorem bounded_table (x : Table.Map I) : bounded (fun i => x i) = x := by
  ext i
  exact bounded_apply ⟨‖x‖,fun i => Table.norm_eval_le x i⟩ i

/-- Separate the width from a discrete label. -/
def separate : Table.Map (Wide × I) →L[ℝ] Fam Wide (Table.Map I) :=
  LinearMap.mkContinuous
    { toFun := fun x => Fam.of (fun u => Table.ofBound (fun i => x (u,i)) .of_discrete ‖x‖
        fun i => Table.norm_eval_le x (u,i)) ‖x‖ fun u =>
          (Table.norm_le (norm_nonneg x)).mpr fun i => Table.norm_eval_le x (u,i)
      map_add' := fun x y => by ext u i; rfl
      map_smul' := fun a x => by ext u i; rfl } 1 fun x => by
    rw [one_mul]
    exact Fam.norm_of (norm_nonneg x) fun u =>
      (Table.norm_le (norm_nonneg x)).mpr fun i => Table.norm_eval_le x (u,i)

omit [Countable I] in
theorem separate_apply (x : Table.Map (Wide × I)) (u : Wide) (i : I) :
    separate x u i = x (u,i) := rfl

/-- Put the width and a discrete label together again. -/
def combine : Fam Wide (Table.Map I) →L[ℝ] Table.Map (Wide × I) :=
  LinearMap.mkContinuous
    { toFun := fun x => Table.ofBound (fun q => x q.1 q.2)
        (measurable_from_prod_countable_left fun _ => measurable_from_top) ‖x‖ fun q =>
        (Table.norm_eval_le (x q.1) q.2).trans (Fam.norm_apply x q.1)
      map_add' := fun x y => by ext q; rfl
      map_smul' := fun a x => by ext q; rfl } 1 fun x => by
    rw [one_mul]
    exact (Table.norm_le (norm_nonneg x)).mpr fun q =>
      (Table.norm_eval_le (x q.1) q.2).trans (Fam.norm_apply x q.1)

theorem combine_apply (x : Fam Wide (Table.Map I)) (u : Wide) (i : I) :
    combine x (u,i) = x u i := rfl

variable {A B b C : ℝ} {hb : 0 < b} {o : Sheet A B b}

/-- The values of the reference table do not depend on the width. -/
def Steady (C : ℝ) (hb : 0 < b) (o : Sheet A B b) (V : Family → ℝ) : Prop :=
  ∀ u : Wide, value C hb o u.width = V

namespace Symbol

/-- Apply an analytic function of countably many quantities. -/
def apply (S : Symbol C hb o I) (hS : S.weight = Weight.one) {V : Family → ℝ}
    (hV : Steady C hb o V) {f : Table.Map I → Table.Map J}
    (hf : AnalyticAt ℝ f (bounded (S.form V))) : Symbol C hb o J :=
  have hval : ∀ᶠ T in 𝓝 o, ∀ u : Wide, separate (S.map T) u = bounded (S.form (value C hb T u.width)) := by
    filter_upwards [S.eval] with T hT u
    refine (bounded_table (separate (S.map T) u)).symm.trans (congrArg bounded (funext fun i => ?_))
    have h := hT u i
    rw [hS,Weight.one_level,mul_one] at h
    exact h
  have hbase : separate (S.map o) = Fam.const Wide (bounded (S.form V)) := by
    ext1 u
    refine (hval.self_of_nhds u).trans ?_
    rw [hV u]
    rfl
  { weight := Weight.one
    form := fun W j => f (bounded (S.form W)) j
    map := fun T => combine (Fam.lift f (separate (S.map T)))
    analytic := by
      have h₁ : AnalyticAt ℝ (fun T => separate (S.map T)) o :=
        ((separate (I := I)).analyticAt _).comp S.analytic
      have h₂ : AnalyticAt ℝ (Fam.lift (U := Wide) f) (separate (S.map o)) :=
        hbase ▸ (Fam.lift_analytic hf).1
      exact ((combine (I := J)).analyticAt _).comp (h₂.comp_of_eq h₁ rfl)
    eval := by
      have h₁ : Tendsto (fun T => separate (S.map T)) (𝓝 o) (𝓝 (Fam.const Wide (bounded (S.form V)))) :=
        hbase ▸ ((separate (I := I)).continuous.tendsto _).comp S.analytic.continuousAt.tendsto
      filter_upwards [hval,h₁.eventually (Fam.lift_analytic (U := Wide) hf).2] with T hT hl u j
      rw [Weight.one_level,mul_one]
      have h₂ := (hl u).trans (congrArg f (hT u))
      exact congrArg (fun x : Table.Map J => x j) h₂ }

end Symbol

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow
end
