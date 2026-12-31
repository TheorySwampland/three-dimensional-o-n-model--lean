module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Division.Convergence

/-! The same spatial cover suffices for any finite list of compact
windows, even when the windows overlap. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Division

open Filter MeasureTheory Reference Reflect.Readout
open QFTInfra.Foundation
open Recovery.Strong.Magnetic (Window info info_le record)
open Carrier.Spin (joint hidden visible letter word_measurable word_bounded word_integrable)
open scoped Topology

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {μ : FieldLaw 2} {U : ℕ → Sensor (Field 2) A} {q : Letters A}

open Recovery.Strong.Exterior (Cylinder)
open Recovery.Separation.Transfer (Square)
open scoped Classical BoundedContinuousFunction

variable [Nonempty A] {ρ : Measure (Space A)} {L : ℕ → Set Site} {V : Set (Point 2)}

def Moments (μ : FieldLaw 2) : Prop :=
  ∀ f : SpinTest 2, HasCompactSupport ⇑f → MemLp (fun ω : Field 2 => ω f) 2 μ.toMeasure

theorem coordinate (hρ : Coupled μ U ρ) (hr : Restores μ U)
    (hm : Moments μ) (hc : Covers L V) (f : Window V) :
    ∃ S : ℕ → Finset Site, ∃ g : ℕ → (Site → A) → ℝ,
      (∀ n, DependsOn (g n) (S n : Set Site)) ∧
      (∀ᶠ n in atTop, (S n : Set Site) ⊆ L n) ∧
      Square ρ (fun n p => g n (letters n p)) (fun p => p.1 f.val) := by
  obtain ⟨S,g,hg,hs,hl⟩ := hr f.val f.property.1
  have hv := hm _ f.property.1
  refine ⟨S,g,hg,?_,hv.comp_measurePreserving hρ.field,fun n =>
    (word_two (hg n) _).comp_measurePreserving (hρ.word rfl),?_⟩
  · filter_upwards [hs,hc _ f.property.1 f.property.2] with n hn h i hi
    exact h i (hn i hi)
  exact hl.congr fun n => (hρ.square n (hg n) hv).symm

theorem cylinder [IsProbabilityMeasure ρ] (hρ : Coupled μ U ρ) (hr : Restores μ U)
    (hm : Moments μ) (hc : Covers L V) {X : Field 2 → ℝ} (hx : Cylinder V X) :
    ∃ S : ℕ → Finset Site, ∃ g : ℕ → (Site → A) → ℝ,
      (∀ n, DependsOn (g n) (S n : Set Site)) ∧
      (∀ᶠ n in atTop, (S n : Set Site) ⊆ L n) ∧
      Tendsto (fun n => ∫ p, (g n (letters n p) - X p.1)^2 ∂ρ) atTop (𝓝 0) := by
  obtain ⟨s,P,rfl⟩ := hx
  choose S g hg hs hl using fun i : ↥s => coordinate hρ hr hm hc i.val
  let Z (n : ℕ) := Finset.univ.biUnion (fun i => S i n)
  refine ⟨Z,fun n y => P (fun i => g i n y),?_,?_,continuous_test hl P⟩
  · intro n y y' h
    refine congrArg P (funext fun i => hg i n fun j hj => h j ?_)
    exact Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,hj⟩
  filter_upwards [eventually_all.mpr hs] with n hn j hj
  obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp hj
  exact hn i hi

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Division
end
