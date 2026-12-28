module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Prefix.Tree

/-! The stop occurs on the first exit from the live part of the
prefix tree. No endpoint information is read on the step of exit.
Thus every ordinary continuation remains available. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Prefix

open MeasureTheory NonGaussian NonGaussian.Bridge Scaling.Thermal.Length.Weak
open scoped ENNReal Classical

variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I] (G : Bridge.Graph I E)
  (a : I) (q : I → ℝ) (B : Plan I) {F : Process I}

def exit (F : Process I) : Process I := B.before (advance G (B.after F))

theorem exit_adapted (hf : adapted F) : adapted (exit G B F) :=
  B.before_adapted (advance_adapted G (B.after_adapted hf))

theorem exit_scale (c : ℝ≥0∞) (hf : adapted F) :
    exit G B (fun u y r => c * F u y r) = fun u y r => c * exit G B F u y r := by
  have he : B.after (fun u y r => c * F u y r) =
      fun u y r => c * B.after F u y r := by
    funext u y r
    simp only [Plan.after,mul_ite,mul_zero]
  unfold exit
  rw [he,advance_scale G c (B.after_adapted hf)]
  funext u y r
  simp only [Plan.before,mul_ite,mul_zero]

theorem exit_series {α : Type} [Countable α] {f : α → Process I}
    (hf : ∀ i, adapted (f i)) :
    exit G B (fun u y r => ∑' i, f i u y r) =
      fun u y r => ∑' i, exit G B (f i) u y r := by
  have he : B.after (fun u y r => ∑' i, f i u y r) =
      fun u y r => ∑' i, B.after (f i) u y r := by
    funext u y r
    by_cases h : B.live u r <;> simp [Plan.after,h]
  unfold exit
  rw [he,advance_series G (fun i => B.after_adapted (hf i))]
  funext u y r
  by_cases h : B.live u r <;> simp [Plan.before,h]

def functional : Functional (Point I) where
  eval f := visit G a q (exit G B (sample f))
  scale := by
    intro c f hf
    have hm := sample_adapted hf
    exact (congrArg (visit G a q) (exit_scale G B c hm)).trans
      (visit_scale G a q c (exit_adapted G B hm))
  series hf := by
    have hm := fun i => sample_adapted (hf i)
    exact (congrArg (visit G a q) (exit_series G B hm)).trans
      (visit_series G a q (fun i => exit_adapted G B (hm i)))

def law := (functional G a q B).measure

theorem law_apply (hf : adapted F) :
    (∫⁻ x : Point I, F x.word x.vertex x.table ∂law G a q B) = visit G a q (exit G B F) :=
  (functional G a q B).integral (measurable_point hf)

theorem exit_identity (hf : adapted F) (u : List I) (y : I) {r : I → ℝ} (hr : 0 ≤ r) :
    exit G B F u y r + advance G (B.before F) u y r =
      B.before (advance G F) u y r := by
  by_cases he : B.live u r
  · unfold exit
    simp only [Plan.before,ite_eq_left he]
    have h := advance_add G (B.after_adapted hf) (B.before_adapted hf)
    have he' : (fun u y r => B.after F u y r + B.before F u y r) = F := by
      funext u y r
      rw [add_comm,B.split]
    rw [he'] at h
    exact (congrFun (congrFun (congrFun h u) y) r).symm
  have ht : advance G (B.before F) u y r = 0 := by
    have h := advance_mono G (F := B.before F) (H := fun _ _ _ => 0) u y hr
      (fun _ _ _ hs => le_of_eq (ite_eq_right fun h' => he (B.parent h' hs)))
    rw [advance_zero] at h
    exact le_antisymm h zero_le
  rw [exit,Plan.before,ite_eq_right he,ht,zero_add,Plan.before,ite_eq_right he]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Prefix
end

/-! The terminal table remains inside the initial rectangle.
Tests of the eventual residual radii are dominated by the ordinary
bridge, independently of the chosen set of vertices. -/

noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Prefix

open MeasureTheory NonGaussian NonGaussian.Bridge Scaling.Thermal.Length.Weak
open scoped ENNReal Classical

variable {I E D : Type} [Fintype I] [Fintype E] [DecidableEq I] (G : Bridge.Graph I E)
  (a : I) {q : I → ℝ} (B : Plan I)

theorem visit_zero :
    visit G a q (fun _ _ _ => 0) = 0 := by
  simpa only [zero_mul] using visit_scale G a q 0 (F := fun _ _ _ => 0)
    (fun _ _ => measurable_const)

theorem law_inside (hq : 0 ≤ q) :
    ∀ᵐ x ∂law G a q B, 0 ≤ x.table ∧ x.table ≤ q := by
  let S : Set (Point I) := {x | ¬(0 ≤ x.table ∧ x.table ≤ q)}
  have hs : MeasurableSet S :=
    ((measurableSet_le measurable_const table_measurable).inter
      (measurableSet_le table_measurable measurable_const)).compl
  let F := sample (S.indicator fun _ => (1:ℝ≥0∞))
  rw [ae_iff]
  change (functional G a q B).measure S = 0
  rw [Functional.measure_apply _ _ hs]
  change visit G a q (exit G B F) = 0
  refine le_antisymm ((visit_mono G a hq (H := fun _ _ _ => 0) ?_).trans_eq
    (visit_zero G a)) zero_le
  intro u y r hr hr'
  rw [exit,Plan.before]
  split
  · refine (advance_mono G (H := fun _ _ _ => 0) u y hr ?_).trans_eq ?_
    · intro j s hs₀ hs₁
      rw [Plan.after]
      split
      · exact le_rfl
      have hx : (⟨u ++ [y],j,s⟩ : Point I) ∉ S := fun h => h ⟨hs₀,hs₁.trans hr'⟩
      exact (Set.indicator_of_notMem hx (fun _ => (1:ℝ≥0∞))).le
    rw [advance_zero]
  exact le_rfl

variable (T : Finset D) (P : D → I)

def payment (F : (I → ℝ) → ℝ≥0∞) : Process I := fun _ => Stop.flow G T P F

theorem payment_adapted {F : (I → ℝ) → ℝ≥0∞} (hf : Measurable F) :
    adapted (payment G T P F) := fun _ _ => Stop.measurable_flow G T P hf _

theorem advance_payment {F : (I → ℝ) → ℝ≥0∞} (hf : Measurable F)
    (u : List I) (y : I) (r : I → ℝ) :
    advance G (payment G T P F) u y r ≤ Stop.flow G T P F y r := by
  apply (ENNReal.mul_le_mul_iff_left (Stop.Z_pos G r).ne' (Stop.Z_finite G r)).mp
  rw [advance,payment,Stop.nextStep_eq G y r (Stop.measurable_flow G T P hf),
    Stop.recursion G T P y r hf]
  unfold Stop.step
  rw [Stop.stay_add G y r (Stop.measurable_finish T P y hf)]
  exact le_add_self

theorem exit_bound (hq : 0 ≤ q) {F : (I → ℝ) → ℝ≥0∞} (hf : Measurable F) :
    visit G a q (exit G B (payment G T P F)) ≤ Stop.flow G T P F a q := by
  have hm := payment_adapted G T P hf
  refine (Stop.telescope G a hq _ (B.before (payment G T P F))
    (exit_adapted G B hm) (B.before_adapted hm) ?_).trans ?_
  · intro u y r hr _
    refine (exit_identity G B hm u y hr).le.trans ?_
    unfold Plan.before
    split
    · exact advance_payment G T P hf u y r
    exact le_rfl
  unfold Plan.before
  split
  · exact le_rfl
  exact zero_le

theorem law_bound (hq : 0 ≤ q) (b : I) {F : (I → ℝ) → ℝ≥0∞} (hf : Measurable F) :
    (∫⁻ x : Point I, Marked.total G x.table x.vertex b F ∂law G a q B) ≤
      Marked.total G q a b F := by
  have h := exit_bound G a B {b} id hq hf
  rw [← law_apply G a q B (payment_adapted G _ _ hf)] at h
  simpa only [payment,Stop.flow,Finset.sum_singleton,id_eq] using h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Prefix
end
