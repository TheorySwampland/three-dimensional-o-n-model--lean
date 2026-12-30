module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Reflect.Weight
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Reported

/-! Reading a test of a full letter configuration on the finite reference table. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Reflect

namespace Readout

open MeasureTheory Finset Reference
open Recovery.Letter (Word)
open scoped Classical

variable {A : Type} {V W : Finset Site} {R : ℕ}
    {f g : (Site → A) → ℝ} {F G : Word A R → ℝ} {E E' : Set (Word A R)}

/-- A local test of the letter field, including fractional tests
obtained by taking the private mean of a coarser event. -/
structure Reads (V : Finset Site) (f : (Site → A) → ℝ) : Prop where
  support : DependsOn f (V : Set Site)
  pos : ∀ w, 0 ≤ f w
  unit : ∀ w, f w ≤ 1

theorem Reads.extend (hf : Reads V f) (h : V ⊆ W) : Reads W f :=
  ⟨hf.support.mono (coe_subset.mpr h),hf.pos,hf.unit⟩

theorem Reads.mul (hf : Reads V f) (hg : Reads W g) : Reads (V ∪ W) (f*g) := by
  refine ⟨fun w u e => ?_,fun w => mul_nonneg (hf.pos w) (hg.pos w),
    fun w => (mul_le_of_le_one_right (hf.pos w) (hg.unit w)).trans (hf.unit w)⟩
  rw [Pi.mul_apply,Pi.mul_apply]
  refine congrArg₂ (·*·) ?_ ?_
  · exact hf.support fun i hi => e _ (mem_union_left _ hi)
  · exact hg.support fun i hi => e _ (mem_union_right _ hi)

def Represents (F : Word A R → ℝ) (f : (Site → A) → ℝ) : Prop :=
  ∀ w, F ((box R).restrict w) = f w

def flag (E : Set (Word A R)) (x : Word A R) : ℝ := if x ∈ E then 1 else 0

theorem Represents.mul (hf : Represents F f) (hg : Represents G g) :
    Represents (F*G) (f*g) := fun w => congrArg₂ (·*·) (hf w) (hg w)

theorem Represents.inter (hf : Represents (flag E) f) (hg : Represents (flag E') g) :
    Represents (flag (E ∩ E')) (f*g) := by
  intro w
  rw [Pi.mul_apply,← hf,← hg]
  by_cases h : (box R).restrict w ∈ E <;> by_cases h' : (box R).restrict w ∈ E' <;>
    simp [flag,h,h']

theorem Reads.table [Nonempty A] (hf : Reads V f) (h : V ⊆ box R) :
    Represents (fun x : Word A R => f (Carrier.extend x)) f := by
  intro w
  exact hf.support fun i hi => congrFun (Carrier.restrict_extend ((box R).restrict w)) ⟨i,h hi⟩

theorem ring (E : Set (Word A R)) {r : ℕ}
    (he : ReadsOn (fun i : ↥(box R) => i.val ∉ box r) (flag E)) :
    Reads (box R \ box r) (fun w => flag E ((box R).restrict w)) :=
  ⟨fun _ _ e => he _ _ fun i hi => e _ (mem_sdiff.mpr ⟨i.property,hi⟩),
    fun _ => by unfold flag; split <;> simp, fun _ => by unfold flag; split <;> simp⟩

variable [MeasurableSpace A]

def expect (p : Letters A) (f : (Site → A) → ℝ) : ℝ := ∫ w, f w ∂p.toMeasure

def total (p q : Letters A) (f : (Site → A) → ℝ) : ℝ := expect p f + expect q f

theorem Reads.expect_nonneg (hf : Reads V f) (p : Letters A) : 0 ≤ expect p f :=
  integral_nonneg hf.pos

variable [Fintype A] [MeasurableSingletonClass A]

theorem Represents.gross_eq (h : Represents F f) (p : Letters A) :
    gross p F = expect p f := by
  have hi := integral_map (μ := p.toMeasure) (measurable_restrict (box R)).aemeasurable
    (measurable_of_countable F).aestronglyMeasurable
  rw [show p.toMeasure.map (box R).restrict = Carrier.words p R from rfl,
    integral_fintype (Integrable.of_finite)] at hi
  simp only [Carrier.words_atom,smul_eq_mul] at hi
  exact hi.trans (integral_congr_ae (.of_forall h))

omit [MeasurableSingletonClass A] in
theorem flag_eq (p : Letters A) (E : Set (Word A R)) :
    gross p (flag E) = chance p (box R) E := by
  simp only [gross,flag,mul_ite,mul_one,mul_zero,chance,sum_filter]

theorem Represents.chance_eq (h : Represents (flag E) f) (p : Letters A) :
    chance p (box R) E = expect p f := (flag_eq p E).symm.trans (h.gross_eq p)

theorem Represents.both_eq (h : Represents (flag E) f) (p q : Letters A) :
    both p q (box R) E = total p q f := congrArg₂ (·+·) (h.chance_eq p) (h.chance_eq q)

theorem Represents.amount_eq (h : Represents F f) (he : Represents (flag E) g) (p q : Letters A) :
    amount p q F E = total p q (f*g) := by
  rw [total,← (h.mul he).gross_eq,← (h.mul he).gross_eq]
  simp only [amount,gross,Pi.mul_apply,flag,mul_ite,mul_one,mul_zero,sum_filter,
    add_mul,← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  split <;> simp

end Readout

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Reflect
end
