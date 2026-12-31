module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Corner.Chart.Result

/-! Two wings around a circle. Only the first wing needs clearance at the two meeting points. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Edge

open Filter Metric Set
open Complex (I)
open UniqueCFT.Geometry.Pulse (above)
open scoped ComplexConjugate Topology ENNReal
open Corner Corner.Thin
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Entropy.PulseWord.Algebra
open UniqueCFT.Entropy.Sweep (PlanarMap PlanarRigid)
open UniqueCFT.Modular UniqueCFT.Modular.Inclusion
open UniqueCFT.Geometry.Wedge (conjugate conjugate_mul)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {P Q Z : Set ℂ} {C c h : ℝ}

def arc (p q : ℂ) : Set ℂ := {w | ((w-p)*conj (q-p)).im < 0}

def wing (p q : ℂ) (C h : ℝ) : Set ℂ :=
  {z | |‖z‖-1| ≤ C*h*min (dist p z) (dist q z)}

def first (p q : ℂ) (C c h : ℝ) : Set ℂ :=
  {z | z ∈ wing p q C h ∧ c*h ≤ min (dist p z) (dist q z) ∧
    ‖z‖⁻¹ • z ∈ arc p q}

def second (p q : ℂ) (C h : ℝ) : Set ℂ :=
  {z | z ∈ wing p q C h ∧ ‖z‖⁻¹ • z ∉ arc p q}

def Wings (G : Ground H) : Prop :=
  ∀ C c : ℝ, 0 < C → 0 < c →
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ p q : ℂ, p ∈ sphere 0 1 → q ∈ sphere 0 1 → p ≠ q →
      ∀ P Q Z, Changes (ball 0 1) (first p q C c h) (second p q C h) P Q Z →
        chargeAt G.vacuum (planeNet G.net P) (planeNet G.net Q) (planeNet G.net Z) ≤
          ENNReal.ofReal (h ^ ((5:ℝ)/4))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Edge
end
