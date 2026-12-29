module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Physical.Increment
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Physical.Ring
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Physical.Pole
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Physical.Quarter

/-! The pole uses a quarter pair, a full exterior and an increment
on the overlap of the two longer arcs. Evaluate all three in the
same unit-radius vacuum and along the same lattice sequence. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Physical

open Set Filter Real MeasureTheory
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep UniqueCFT.Entropy.Pulse
open UniqueCFT.Entropy.PulseWord.Algebra
open UniqueCFT.Geometry.Wedge (Net)
open Plane (entropy)
open scoped Topology ENNReal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

def poleValue (Ω : H) (M : Set ℂ → VonNeumannAlgebra H) (κ : ℝ) :=
  mutualInfo Ω (M (north κ)) (M (south κ)) + ring Ω M κ -
    (amount Ω M (Physical.outer κ ∩ inner κ) (Physical.outer κ) (inner κ)).toReal

variable [TopologicalSpace.SeparableSpace H] {Ω : H} {P : Net H} {κ : ℝ}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {t : ℕ → ℝ}

theorem Observation.pole_limit (q : Observation ν Ω P t) (hκ : κ ∈ Ioo (1:ℝ) 2)
    (ha : Regular Ω (planeNet P) north south κ)
    (hb : ContinuousAt (ring Ω (planeNet P)) κ) (hc : Label Ω (planeNet P) Physical.outer inner κ)
    (u : ℝ) :
    amount Ω (planeNet P) (Physical.outer κ ∩ inner κ) (Physical.outer κ) (inner κ) ≠ ⊤ ∧
      Tendsto (fun i => Loop.Ratio.pole (entropy ν) (κ*exp (t i+u)) (exp (t i+u)))
        atTop (𝓝 (poleValue Ω (planeNet P) κ)) := by
  have hs := Plane.strip q.state
  have h₁ := quarter (r := fun i => exp (t i + u)) ha hκ (q.shift hκ u)
    (fun _ => exp_pos _) hs.submod
  have h₂ := q.ring_limit hκ hb u
  obtain ⟨he,hf⟩ := pole_facing hκ
  obtain ⟨hg,h₃⟩ := q.condition hκ outer_nested inner_nested he hf (pole_shape hs.translate hκ) hc u
  exact ⟨hg,((h₁.add h₂).sub h₃).congr fun i => (pole_eq hs hκ (exp_pos (t i+u))).symm⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Physical
end
