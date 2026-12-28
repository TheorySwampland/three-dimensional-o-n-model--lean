module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Mark
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Periodic.Obtain

/-! Take the frame size and the bound for a marked visit before
requesting accuracies. At each fixed scale only the side of the
periodic graph must then be sufficiently large. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain

open Filter MeasureTheory StatisticalMechanics PhaseDiagram NonGaussian Bridge
open PhaseDiagram.Threshold (Side Cube)
open Relative.Probe (frame)
open Relative.Weak (State)
open NonGaussian.Threshold (free_at_chi)
open Region (place)

local notation "ν" => XY.freeState betaChi

def Supplied (r : Arrival.Demand) : Prop :=
  ∀ v : ℕ, ∃ δ > (0:ℝ), ∀ S : Arrival, S.Bounds ν v → Local.Legs ν v S →
    Weak.Interior ν (State.ofGraph S.graph S.q S.P) (frame S.o v) δ →
    S.Wide (Calm.shortageDemand ν) v → S.Wide r v

variable {B : ℕ} {σ : ℝ}

theorem available (hσ : 0 ≤ σ) (hσ' : σ < 3) (hB : Displace.Collar B) :
    ∃ (M : ℕ) (R : ℝ), 16 ≤ M ∧ 0 < R ∧ ∀ r : Arrival.Demand, Supplied r →
      ∀ v : ℕ, ∀ᶠ P : Side in atTop, Stage.Access P M B v σ R r := by
  obtain ⟨M,hM,haccess⟩ := Periodic.obtain_on
  obtain ⟨R,hR,hrate⟩ := Layer.rate free_at_chi hσ hσ' hB
  refine ⟨M,R,hM,hR,?_⟩
  intro r hr v
  obtain ⟨ε,hε,he⟩ := hr v
  obtain ⟨δ,hδ,hd⟩ := hrate v
  have ht := lt_min hε hδ
  filter_upwards [haccess M le_rfl v ht] with P hh
  intro Ω _ z hg o x a q hq hu hl hc S
  have eq : S = Periodic.panelAt o z.loc (z.loc x) a q := by
    change z.probe (place o) x a q = _
    rw [Stage.probe,hg]
    rfl
  rw [eq]
  obtain ⟨hb,hg',hi,hm,hc',hs⟩ := hh o z.loc (z.loc x) a q hq hu hl hc
  refine ⟨hb,he _ hb hg' (hi.mono ht (min_le_left ..)) hs,?_⟩
  intro p hv ho hs'
  refine hd p _ hv.le ⟨ho,?_⟩ ?_ ?_
  · rw [hv]
    exact hs'.mono hM
  · rw [hv]
    exact hc'
  rw [hv]
  exact hm.mono ht (min_le_right ..)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain
end
