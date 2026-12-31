module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Edge.Network

/-! Vacuum estimate for the two differences of intersecting disks with a fine cutoff on one side. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Edge

open Filter Metric Set
open Complex (I)
open Corner Corner.Thin
open scoped ComplexConjugate ENNReal Topology
open UniqueCFT.Entropy.PulseWord.Algebra (chargeAt)
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Modular.Inclusion (Ground)
open UniqueCFT.Geometry.Pulse (above)

variable {a b p q z : ℂ} {r s c C h : ℝ}

def lensTip (a b p q : ℂ) (r s h : ℝ) :=
  (ball a r \ ball b s) ∩ {z | h^15 ≤ min (dist z p) (dist z q)}

def Lens {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (G : Ground H) : Prop :=
  ∀ c C : ℝ, 0 < c → 0 < C →
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ p q a b : ℂ, ∀ r s : ℝ,
      p ∈ sphere a r → p ∈ sphere b s → q ∈ sphere a r → q ∈ sphere b s →
      dist p q ∈ Icc (c*h) (C*h) → r ∈ Icc c C → s ∈ Icc c C →
      dist a b ≤ r+s-c →
      ∀ P Q Z, Changes (ball a r) (lensTip a b p q r s h) (ball b s \ ball a r) P Q Z →
        chargeAt G.vacuum (planeNet G.net P) (planeNet G.net Q) (planeNet G.net Z) ≤
          ENNReal.ofReal (h ^ ((5:ℝ)/4))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Edge
end
