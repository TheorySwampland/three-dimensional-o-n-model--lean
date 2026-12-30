module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Sweep.Exchange
import Mathlib.Tactic.Linarith

/-! At a failed crossing the capital covers the loss,
or one of the two samples already has all hits on a listed set.
Which side supplies the hits is decided only at this point. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Sweep

open Finset Function MeasureTheory ProbabilityTheory
open Stress.Fixed.Gap.Report (Test)
open Frontier (Bounded Reads Compare Cross alarm bounded_alarm triggered mem_triggered)
open scoped Classical ProbabilityTheory

variable {T Ω A : Type} [MeasurableSpace Ω] {s : State T} {i : T}
    {θ δ : ℝ} {W : State T → ℝ} {μ ν : Measure Ω} {f g : Ω → ℝ}
    {P Q : Kernel Ω Ω} {J : T → Ω → ℝ} {a : Ω → A} {F : Finset (Finset T)}

def Seen (s : State T) (J : T → Ω → ℝ) (μ ν : Measure Ω) : Prop :=
  ∀ i, s i = .hit → (∀ᵐ x ∂μ, J i x = 1) ∨ (∀ᵐ y ∂ν, J i y = 1)

def Secures (F : Finset (Finset T)) (W : State T → ℝ) (s : State T) : Prop :=
  1 ≤ W s ∨ ∀ U V : Finset T, (∀ i, s i = .hit → i ∈ U ∨ i ∈ V) →
    ∃ S ∈ F, S ⊆ U ∨ S ⊆ V

variable [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

private theorem certain {S : Finset T} (hs : S ∈ F) (hj : ∀ i ∈ S, ∀ᵐ x ∂μ, J i x = 1) :
    (∫ x, alarm F J x ∂μ) = 1 := by
  have ht : ∀ᵐ x ∂μ, ∀ i : ↥S, J i x = 1 := ae_all_iff.mpr fun i => hj i i.property
  refine (integral_congr_ae (g := fun _ => (1:ℝ)) ?_).trans (by simp)
  filter_upwards [ht] with x hx
  have hb : x ∈ triggered F J := mem_triggered.mpr ⟨S,hs,fun i hi => hx ⟨i,hi⟩⟩
  exact Set.indicator_of_mem hb _

theorem Secures.total [Fintype T] (h : Secures F W s) (hv : Seen s J μ ν)
    (hw : 0 ≤ W s) (hj : ∀ i, Bounded (J i)) :
    1 ≤ W s + (∫ x, alarm F J x ∂μ) + ∫ x, alarm F J x ∂ν := by
  have hm : 0 ≤ ∫ x, alarm F J x ∂μ := integral_nonneg (bounded_alarm hj _).lower
  have hn : 0 ≤ ∫ x, alarm F J x ∂ν := integral_nonneg (bounded_alarm hj _).lower
  rcases h with h|h
  · linarith only [hm,hn,h]
  let U := univ.filter fun i => ∀ᵐ x ∂μ, J i x = 1
  let V := univ.filter fun i => ∀ᵐ x ∂ν, J i x = 1
  obtain ⟨S,hS,h'⟩ := h U V (fun i hi => by simpa [U,V] using hv i hi)
  rcases h' with h'|h'
  · rw [certain hS (J := J) (μ := μ) (fun i hi => (mem_filter.mp (h' hi)).2)]
    linarith only [hw,hn]
  rw [certain hS (J := J) (μ := ν) (fun i hi => (mem_filter.mp (h' hi)).2)]
  linarith only [hw,hm]

theorem subtract (hf : Bounded f) (hg : Bounded g) :
    gap μ ν (fun x => f x - g x) (fun y => f y + g y) =
      gap μ ν f f - (∫ x, g x ∂μ) - ∫ x, g x ∂ν := by
  rw [gap,gap,integral_sub (hf.integrable _) (hg.integrable _),
    integral_add (hf.integrable _) (hg.integrable _)]
  ring

omit [IsProbabilityMeasure ν] in
theorem full_loss (hf : Bounded f) : gap μ ν f f ≤ 1 := by
  have hp : (∫ x, f x ∂μ) ≤ 1 :=
    (integral_mono (hf.integrable _) (integrable_const _) hf.upper).trans_eq (by simp)
  exact (sub_le_self _ (integral_nonneg hf.lower)).trans hp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Sweep
end
