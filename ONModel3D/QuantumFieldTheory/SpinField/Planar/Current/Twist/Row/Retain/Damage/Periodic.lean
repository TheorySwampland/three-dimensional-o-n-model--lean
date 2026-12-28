module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Damage.Guard
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Periodic.Strong

/-! On the periodic graph, a single local chart with unit radii
supplies the comparison for any retained scale and entrance vertex.
The lower bound on the side length is independent of the chart radius. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Stage

open Filter MeasureTheory StatisticalMechanics PhaseDiagram NonGaussian Bridge
open PhaseDiagram.Threshold (Side Cube)
open Bridge.Prediction (region)
open Relative.Probe (frame frame_outside)

theorem periodic_guard {δ : ℝ} (v : ℕ) (hδ : 0 < δ) :
    ∀ᶠ P : Side in atTop, ∀ {Ω : Type} [MeasurableSpace Ω]
      (z : Stage (Cube P) (Susceptibility.Torus.Edge P) Ω), z.graph = Region.graph P →
      ∀ (o x a : Cube P) (q : Cube P → ℝ) (H : ℕ), 0 ≤ q → q ≤ 1 →
      (∀ i, z.loc i ∈ region (z.loc x) (H * 2^v) → Region.place o (z.loc i) = i) →
      (∀ y ∈ region (z.loc x) (H * 2^v), z.loc (Region.place o y) = y) →
      (∀ y ∈ region (z.loc x) (H * 2^v), q (Region.place o y) = 1) →
      Margin.Guard (XY.freeState betaChi) H v (z.probe (Region.place o) x a q) δ := by
  filter_upwards [Retain.Periodic.strong (16 * 2^v) hδ] with P hp
  intro Ω _ z hz o x a q H hn hu hl hr hc
  refine ⟨hn,hu,hl,hr,hc,?_,?_⟩
  · change Margin.Inside z.graph (Region.place o) (region (z.loc x) (H * 2^v))
    rw [hz]
    exact Margin.Inside.periodic fun y hy t ht he =>
      (hr y hy).symm.trans ((congrArg z.loc he).trans (hr t ht))
  change Retain.Weak.Strong (XY.freeState betaChi)
    (Relative.Weak.State.ofGraph z.graph 1 (Region.place o)) (frame (z.loc x) v) δ
  rw [hz]
  exact (hp o (z.loc x) 1 le_rfl).restrict (frame_outside (z.loc x) v)

variable {P : Side} {Ω : Type} [MeasurableSpace Ω]
    {z : Stage (Cube P) (Susceptibility.Torus.Edge P) Ω} {o : Cube P} {n m : ℕ}

/-- An initial clock and coordinates can be checked on a larger chart
before selecting any segment or entrance. -/
def Intact (z : Stage (Cube P) (Susceptibility.Torus.Edge P) Ω) (o : Cube P) (n : ℕ) : Prop :=
  ∀ x ∈ z.ends, (∀ i, z.loc i ∈ region (z.loc x) n → Region.place o (z.loc i) = i) ∧
    (∀ y ∈ region (z.loc x) n, z.loc (Region.place o y) = y) ∧
    (∀ y ∈ region (z.loc x) n, z.initial (Region.place o y) = 1)

theorem Intact.mono (h : z.Intact o n) (hm : m ≤ n) : z.Intact o m := by
  intro x hx
  obtain ⟨hl,hr,hc⟩ := h x hx
  have hs := Prediction.region_mono (z.loc x) hm
  exact ⟨fun i hi => hl i (hs hi),fun y hy => hr y (hs hy),fun y hy => hc y (hs hy)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Stage
