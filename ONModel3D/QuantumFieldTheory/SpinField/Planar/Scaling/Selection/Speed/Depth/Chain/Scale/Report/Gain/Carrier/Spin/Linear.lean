module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Gibbs
import Mathlib.Tactic.Ring

/-! The representation by hidden and private inputs is linear. A change
of the inputs which represents zero may be added at any time. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin

open MeasureTheory Reference Finset NonGaussian Critical Stress.Fixed
open Meet.Reading (Hilbert)
open scoped Classical RealInnerProductSpace

local notation "Ω" => SpinConfiguration 2

variable {A : Type} [Fintype A] {U : Sensor Ω A} {ν : ProbabilityMeasure Ω}

/-- Bounded inputs on the spins. -/
def Bounded (X : Ω → ℝ) (V : Ω → A → ℝ) : Prop :=
  IsBoundedObservable X ∧ ∀ a, IsBoundedObservable fun σ => V σ a

theorem bounded_sum {I : Type*} (s : Finset I) {X : I → Ω → ℝ}
    (h : ∀ i ∈ s, IsBoundedObservable (X i)) : IsBoundedObservable fun σ => ∑ i ∈ s, X i σ := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [sum_empty]
    exact .of_continuous continuous_const
  | insert i s hi ih =>
    simp only [sum_insert hi]
    exact (h i (mem_insert_self _ _)).add (ih fun j hj => h j (mem_insert_of_mem hj))

omit [Fintype A] in
theorem Bounded.sum {I : Type*} (s : Finset I) {X : I → Ω → ℝ} {V : I → Ω → A → ℝ}
    (h : ∀ i ∈ s, Bounded (X i) (V i)) :
    Bounded (fun σ => ∑ i ∈ s, X i σ) (fun σ a => ∑ i ∈ s, V i σ a) :=
  ⟨bounded_sum s fun i hi => (h i hi).1,fun a => bounded_sum s fun i hi => (h i hi).2 a⟩

omit [Fintype A] in
theorem Bounded.smul {X : Ω → ℝ} {V : Ω → A → ℝ} (h : Bounded X V) (c : ℝ) :
    Bounded (fun σ => c*X σ) (fun σ a => c*V σ a) := ⟨h.1.smul c,fun a => (h.2 a).smul c⟩

theorem mark_sum {I : Type*} (s : Finset I) (V : I → Ω → A → ℝ) (S : Finset Site) (x : ↥S → A)
    (u : Site) (σ : Ω) :
    mark U (fun σ a => ∑ i ∈ s, V i σ a) S x u σ = ∑ i ∈ s, mark U (V i) S x u σ := by
  unfold mark
  split_ifs
  · exact sum_div _ _ _
  · exact sum_const_zero.symm

theorem mark_scale (c : ℝ) (V : Ω → A → ℝ) (S : Finset Site) (x : ↥S → A) (u : Site) (σ : Ω) :
    mark U (fun σ a => c*V σ a) S x u σ = c*mark U V S x u σ := by
  unfold mark
  split_ifs
  · exact mul_div_assoc _ _ _
  · exact (mul_zero c).symm

theorem Bounded.score_integrable {X : Ω → ℝ} {V : Ω → A → ℝ} (h : Bounded X V) (S : Finset Site)
    (x : ↥S → A) : Integrable (score U X V S x) ν.toMeasure := by
  have hp := prob_bounded U S x
  by_cases hs : 0 ∈ S
  · have he : score U X V S x = fun σ => X σ*prob U S x σ+mark U V S x 0 σ*prob U S x σ :=
      funext fun σ => add_mul _ _ _
    rw [he]
    refine ((h.1.mul hp).integrable ν).add ?_
    obtain ⟨C,hC⟩ := (h.2 (x ⟨0,hs⟩)).2
    refine (integrable_const C).mono' ((mark_measurable U (fun a => (h.2 a).1) S x 0).mul
      hp.1).aestronglyMeasurable (.of_forall fun σ => ?_)
    rw [Real.norm_eq_abs,mark_split U V x hs,abs_mul]
    have hr : |∏ i ∈ univ.erase (⟨0,hs⟩ : ↥S), (U.read σ i.val).mass (x i)| ≤ 1 := by
      rw [abs_of_nonneg (prod_nonneg fun i _ => ((U.read σ i.val).positive (x i)).le)]
      exact prod_le_one₀ (fun i _ => ((U.read σ i.val).positive (x i)).le)
        fun i _ => (U.read σ i.val).le_one _
    exact (mul_le_mul (hC σ) hr (abs_nonneg _) ((abs_nonneg _).trans (hC σ))).trans_eq (mul_one C)
  · have he : score U X V S x = fun σ => X σ*prob U S x σ := funext fun σ => by
      rw [score,mark,dite_eq_right hs,add_zero]
    rw [he]
    exact (h.1.mul hp).integrable ν

variable [MeasurableSpace A] [MeasurableSingletonClass A] {q : Letters A}

theorem Reads.sum {I : Type*} (s : Finset I) {F : I → Hilbert q} {X : I → Ω → ℝ}
    {V : I → Ω → A → ℝ} (h : ∀ i ∈ s, Reads U ν (F i) (X i) (V i))
    (hb : ∀ i ∈ s, Bounded (X i) (V i)) :
    Reads U ν (∑ i ∈ s, F i) (fun σ => ∑ i ∈ s, X i σ) (fun σ a => ∑ i ∈ s, V i σ a) := by
  intro S x
  rw [inner_sum,sum_congr rfl fun i hi => h i hi S x,
    ← integral_finsetSum _ fun i hi => (hb i hi).score_integrable S x]
  refine integral_congr_ae (.of_forall fun σ => ?_)
  change ∑ i ∈ s, score U (X i) (V i) S x σ = score U _ _ S x σ
  simp only [score]
  rw [mark_sum,← sum_add_distrib,sum_mul]

theorem Reads.smul {F : Hilbert q} {X : Ω → ℝ} {V : Ω → A → ℝ} (h : Reads U ν F X V) (c : ℝ) :
    Reads U ν (c • F) (fun σ => c*X σ) (fun σ a => c*V σ a) := by
  intro S x
  rw [inner_smul_right,h S x,← integral_const_mul]
  refine integral_congr_ae (.of_forall fun σ => ?_)
  change c*score U X V S x σ = score U _ _ S x σ
  rw [score,score,mark_scale]
  ring

theorem Reads.add {F G : Hilbert q} {X Y : Ω → ℝ} {V W : Ω → A → ℝ} (hF : Reads U ν F X V)
    (hG : Reads U ν G Y W) (h : Bounded X V) (h' : Bounded Y W) :
    Reads U ν (F+G) (fun σ => X σ+Y σ) (fun σ a => V σ a+W σ a) := by
  have := Reads.sum (U := U) (ν := ν) (univ : Finset Bool) (F := fun i => if i then F else G)
    (X := fun i => if i then X else Y) (V := fun i => if i then V else W)
    (fun i _ => by cases i <;> [exact hG; exact hF]) (fun i _ => by cases i <;> [exact h'; exact h])
  simpa only [Fintype.sum_bool] using! this

/-- Inputs which pair to zero with every finite word. -/
theorem Reads.change {F : Hilbert q} {X Y : Ω → ℝ} {V W : Ω → A → ℝ} (hF : Reads U ν F X V)
    (h₀ : Reads U ν (0 : Hilbert q) Y W) (h : Bounded X V) (h' : Bounded Y W) :
    Reads U ν F (fun σ => X σ+Y σ) (fun σ a => V σ a+W σ a) := by
  simpa only [add_zero] using hF.add h₀ h h'

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin
end
