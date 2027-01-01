module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Placement.Twist

/-! When two placements and their local scale functions intertwine the coordinate actions, the complete transformed compact tests are equal. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Placement

open MeasureTheory Filter Reference
open Critical
open QFTInfra.Foundation (Point)
open UniqueCFT.Report (Law)
open Recovery.Smooth.Exterior
open Meet.Restart (Tight)
open scoped Classical Topology


variable {A I : Type} [Fintype A] {U : Reader A}
open Recovery.Smooth.Exterior.Ball (Compact read values measurable_values)


open Finset
variable {Φ : Point 2 → Point 2} {w : Point 2 → ℝ} {g : Index → SpinTest 2}

open Recovery.Letter.Restart.Symmetry (Group3 point point_linear spin site)
open Meet.Restart.Tagged.Omit (transform spatial internal)
variable {G C : Group3} {Ψ : Point 2 → Point 2} {v : Point 2 → ℝ}
    {q : Index → SpinTest 2} {x : Point 2}

structure Correspond (G C : Group3) (Φ Ψ : Point 2 → Point 2) (w v : Point 2 → ℝ) : Prop where
  color : G.2 = C.2
  point : ∀ x ∈ core (1/2), Φ (point_linear C.1 x) = point_linear G.1 (Ψ x)
  factor : ∀ x ∈ core (1/2), w (point_linear C.1 x) = v x

theorem Correspond.test (h : Correspond G C Φ Ψ w v) (hf : Pullback Φ w g)
    (hq : Pullback Ψ v q) (i : Index) : turnTest G (q i) = g (turnIndex C i) := by
  apply SchwartzMap.ext
  intro x
  rw [turn_value]
  by_cases he : ∃ y ∈ core (1/2), point_linear G.1 (Ψ y) = x
  · obtain ⟨y,hy,rfl⟩ := he
    rw [LinearIsometryEquiv.symm_apply_apply,hq.value y hy,← h.point y hy,
      hf.value _ (turned_core C hy),turned,h.factor _ hy,h.color,map_smul]
  have hu : q i ((point_linear G.1).symm x) = 0 := by
    by_contra hn
    obtain ⟨y,hy,ht⟩ := hq.supported _ _ hn
    exact he ⟨y,hy,by rw [ht,LinearIsometryEquiv.apply_symm_apply]⟩
  rw [hu,map_zero]
  symm
  by_contra hn
  obtain ⟨u,hu,ht⟩ := hf.supported _ _ hn
  obtain ⟨y,hy,rfl⟩ := core_preimage C hu
  exact he ⟨y,hy,(h.point _ hy).symm.trans ht⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Placement
end
