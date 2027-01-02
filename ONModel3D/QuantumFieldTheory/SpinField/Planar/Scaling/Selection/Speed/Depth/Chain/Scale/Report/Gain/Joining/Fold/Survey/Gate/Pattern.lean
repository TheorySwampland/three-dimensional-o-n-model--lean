module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Survey.Gate.Volume
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Survey.Gate.Restart

/-! The mass of each coarse word is an ordinary finite cylinder expectation. Its lower bound transfers to every agreeing restart. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Raw.Gate

open Finset Filter MeasureTheory ProbabilityTheory StatisticalMechanics
open Frontier (Bounded reading moment)
open Precision.Portion (Moment)
open Growth.Private (Volume)
open Reference Reflect.Readout
open scoped Classical Topology

variable {A U I : Type} [Fintype A] [Fintype U] {m : ℕ}
    {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {v : Volume ν A U m} {n i : ℕ} {R : I → Set (QFTInfra.Foundation.Point 2)}
    {κ δ r : ℝ}


variable {S : Finset Site}

def wordEvent {A : Type} (S : Finset Site) (p : ↥S → A) :=
  (S.restrict (π := fun _ : Site => A) ⁻¹' ({p} : Set (↥S → A))).indicator (fun _ : Site → A => (1:ℝ))

theorem word_reads {A : Type} (S : Finset Site) (p : ↥S → A) :
    Reads S (wordEvent S p) := by
  constructor
  · intro x y h
    have he : S.restrict x = S.restrict y := funext fun i => h _ i.property
    simp only [wordEvent,Set.indicator,Set.mem_preimage,he]
  · intro x
    simp only [wordEvent,Set.indicator]
    split <;> simp
  intro x
  simp only [wordEvent,Set.indicator]
  split <;> simp

variable [MeasurableSpace A] [MeasurableSingletonClass A] {q : Letters A}

omit [Fintype A] in
theorem event_mean (q : Letters A) (S : Finset Site) (p : ↥S → A) :
    Reflect.Readout.expect q (wordEvent S p) = entries q S p := by
  have hs : MeasurableSet (S.restrict (π := fun _ : Site => A) ⁻¹' ({p} : Set (↥S → A))) :=
    (Finset.measurable_restrict S) (measurableSet_singleton p)
  rw [Reflect.Readout.expect,wordEvent,integral_indicator hs,setIntegral_const,smul_eq_mul,mul_one]
  rfl

def wordView (v : Volume ν A U m) (i : ℕ) (S : Finset Site) (x : v.State) :=
  S.restrict (v.observe i x)

def Minimum (v : Volume ν A U m) (i : ℕ) (S : Finset Site) (δ : ℝ) : Prop :=
  ∀ p : ↥S → A, δ ≤ ∫ x, probe v i (wordEvent S p) x ∂v.weight.law

omit [MeasurableSpace A] [MeasurableSingletonClass A] in
theorem Minimum.trans {w : Volume ν A U m}
    (h : Minimum v i S δ) (he : Agrees v w i S) : Minimum w i S δ := by
  intro p
  rw [← he _ (word_reads S p)]
  exact h p

omit [MeasurableSpace A] [MeasurableSingletonClass A] in
theorem Minimum.floor (h : Minimum v i S δ) :
    Floor v.weight (Evidence.record (wordView v i S)) δ := by
  intro x
  let f := wordView v i S
  let T := {y : Sample v | (Evidence.record f).same x y}
  have he : T = {y : Sample v | f y.2 = f x.2} := by
    ext y
    exact ⟨fun g => g.2,fun g => ⟨fun _ hi => (notMem_empty _ hi).elim,g⟩⟩
  have hm : MeasurableSet T := by
    rw [he]
    exact measurable_snd (Set.toFinite {z | f z = f x.2}).measurableSet
  have hg : probe v i (wordEvent S (f x.2)) = T.indicator (fun _ => 1) := by
    rw [he]
    rfl
  have hv := h (f x.2)
  rw [hg,integral_indicator hm,setIntegral_const,smul_eq_mul,mul_one] at hv
  exact hv

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Raw.Gate
end
