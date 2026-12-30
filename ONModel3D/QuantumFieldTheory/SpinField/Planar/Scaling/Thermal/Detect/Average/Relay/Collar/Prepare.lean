module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Relay.Wide
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Relay.Collar.Tail
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Kernel

/-! Use the full state of the current row as the reference for both
wires. The exterior law enters only in the estimate of the rejected set. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Window.Ramp.Budget.Trial.Relay.Collar

open MeasureTheory StatisticalMechanics PhaseDiagram LayerBridge.Surface
open Equator.Window.Ramp.Budget.Plan.Scale
open Equator.Window.Ramp.Budget.Trial.Relay (cost signal error cube_inside
  budget_measurable budget_event_on continuous_signal Centered)

def Ready (β : ℝ) (ν : State) (α C K h N : ℝ) : Prop :=
  ∀ {x : ℝ} {r : ℕ} {η : State} {o : Site} {T J : Finset Site},
    Plan.Scale.Level β ν α C N h r x →
    (radius r N 1 : ℝ) * Thermal.m β ≤ 1 →
    FreeExterior β η (move o (box (128 * wallRadius r N α h x))) →
    neighborhood (move o (box (wallRadius r N α h x))) ⊆ T →
    neighborhood T \ T ⊆ J → Updates β T η →
      Prepared β ν ν η o T J α K N h x r (1/N^49)

theorem trial_wires (ht : Current.BoundedTwist) :
    ∃ (L : ℕ) (K : ℝ), 1 ≤ K ∧
      ∀ {β : ℝ} {ν : State} (o : Site) {l d : ℕ}, Row β ν → 1 ≤ l → L*l ≤ d →
        (8:ℝ)*d*m β ≤ 1 → Wired β ν ν o l d K ∧
          ∀ σ i, |signal β ν (move o (box d)) (move o (box l)) σ i| ≤ 1 := by
  obtain ⟨L,K,_,hK,hw⟩ := Infrared.Panel.White.Kernel.wires ht
  refine ⟨L,K,hK,?_⟩
  intro β ν o l d hν hl hd hm
  rw [hν.state]
  obtain ⟨h₁,_,h₂⟩ := hw ⟨β,hν.band⟩ o l d hl hd hm
  exact ⟨h₁,h₂⟩

variable {β α C K N h x B : ℝ} {ν η : State} {o : Site} {T J : Finset Site} {r p : ℕ}

private theorem reference_row (hν : Row β ν) (D : Finset Site) : Reference β ν ν D :=
  ⟨inRegion_of_gibbs hν.gibbs D,
    fun _ _ x _ y _ => (Wick.inner_translate hν x y).le,
    fun F _ => Centered.full hν.free F⟩

theorem prepared_of_moment (t : Plan.Scale.Level β ν α C N h r x)
    (hw : Wired β ν ν o (trialRadius r N α h x) (wallRadius r N α h x) K)
    (hs : Wired β ν ν o (2 * radius r N x) (wallRadius r N α h x) K)
    (hv : ∀ σ i, |predictor β ν o r N α h x σ i| ≤ 1)
    (hd : neighborhood (move o (box (wallRadius r N α h x))) ⊆ T)
    (hj : neighborhood T \ T ⊆ J) (hη : Updates β T η)
    (hp : Even p) (hb : 0 ≤ B)
    (he : (∫ σ, error β ν (move o (box (wallRadius r N α h x)))
      (move o (box (trialRadius r N α h x))) (predictor β ν o r N α h x) σ ^ p ∂η.toMeasure) ≤
        (B * cost ν (trialRadius r N α h x) (wallRadius r N α h x)) ^ p)
    (hu : B ^ p * N ^ (-(epsilon α * h) / 4 * p) ≤ 1/N^49) :
    Prepared β ν ν η o T J α K N h x r (1/N^49) := by
  have hl : move o (box (trialRadius r N α h x)) ⊆ move o (box (wallRadius r N α h x)) :=
    cube_inside o t.radii.2.1.le
  exact ⟨reference_row t.growth.free _,hw,hs,continuous_signal _ _ _ _,hv,
    budget_measurable _ _ _ _ _ _,budget_event_on _ _ hl hd hj _,
    (exceptional t hη (continuous_signal _ _ _ _) hp hb he).trans hu⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Window.Ramp.Budget.Trial.Relay.Collar
end
