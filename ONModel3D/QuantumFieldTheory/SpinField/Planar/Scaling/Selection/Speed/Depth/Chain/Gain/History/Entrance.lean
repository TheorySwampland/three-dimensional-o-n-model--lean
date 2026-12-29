module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Gain.History
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Seed.Trail
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Seed.Harmonic

/-! Changing the entrance unit, or selecting the fixed trigonometric
entrance, preserves continuity of every mass in the genuine local sensor. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Seed

open Critical MeasureTheory NonGaussian
open Recovery.Layer.Match Recovery.Letter
open Meet.Restart
open UniqueCFT.Report (Law)
local notation "Ω" => SpinConfiguration 2

theorem scaled_continuous {I A : Type} [Fintype I] [Fintype A]
    (ν : ProbabilityMeasure Ω) (f : I → RealTest) (T : Tag.Vector I → Law A)
    (hT : ∀ a, Continuous (fun x => (T x).mass a)) (a : ℝ) (L : ℕ) :
    ∀ i b, Continuous (fun σ => ((scaled ν f T hT a L).read σ i).mass b) := by
  intro i b
  unfold scaled
  exact Gain.stair_continuous ν L _ _ _ _ i b

theorem harmonic_continuous {I A : Type} [Fintype I] [Fintype A]
    (ν : ProbabilityMeasure Ω) (ψ : RealTest) (f : I → RealTest) (R : Tag.Vector I → Law A)
    (e : Tag.Gain) (freq : ℝ) (u : ℕ) (s a : ℝ) (L : ℕ) :
    ∀ i b, Continuous (fun σ => ((scaled ν (Tag.tests ψ f) (Tag.channel e (trial R u s) freq)
      (Tag.channel_continuous e _ freq (trial_continuous R u s)) a L).read σ i).mass b) :=
  scaled_continuous ν _ _ _ a L

variable {ν : ProbabilityMeasure Ω} {S : LatticeFamily} {A : Type} [Fintype A] [MeasurableSpace A]
    {q r : ℕ} {ψ : RealTest} {f : Piece.Row q r → RealTest}
    {R : Tag.Vector (Piece.Row q r) → Law A} {e : Tag.Gain} {ε d : ℝ}

theorem read_continuous (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : Tag.Fits ν ε f R e d) (hψ : Stair.Interior ψ) (freq : ℝ) (b : Spacing → Spacing)
    (L : ℕ) : ∀ i a, Continuous (fun σ => ((sensor (Tagged.tight h freq hψ) hS b L).read σ i).mass a) := by
  intro i a
  simp_rw [read hν hS h hψ freq b L]
  let c : ℝ := (b (Meet.Restart.mesh L)).val / (boxUnit hν (Meet.Restart.mesh L)).val
  have hc : Continuous (fun x : Tag.Vector (Option (Piece.Row q r)) => c • x) := by fun_prop
  exact (Tag.channel_continuous e R freq h.continuous a).comp
    (hc.comp (Stair.continuous_readings ν 0 L (Tag.menu ψ f) Prod.snd i))

theorem trail_continuous {J : Type} [Fintype J] (hν : IsFreeBoundaryState betaChi ν)
    (hS : IsRawField S) (h : Tag.Fits ν ε f R e d) (hψ : Stair.Interior ψ)
    (P : ℕ → Prop) (freq : ℝ) (g : J → RealTest) (m : ℕ) (z t : ℝ) (b : Spacing → Spacing)
    (L n : ℕ) : ∀ i a, Continuous (fun σ => ((trail hS h hψ P freq g m z t b L n).read σ i).mass a) := by
  unfold trail
  exact Gain.report_continuous P _ _ hS b L (read_continuous hν hS h hψ freq b) n

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Seed
end
