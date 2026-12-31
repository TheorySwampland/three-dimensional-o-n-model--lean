module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Jet.Recursion
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Physical.Center
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Physical.Stable

/-! A single sequence of finite solution maps can be used at every
degree, with independent moment requests on the field and the row. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Jet

open Filter Reference
open Meet.Green (discount)
open Meet.Reading (positive)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Recovery.Letter.Restart.Symmetry (Group3)
open Chain.Scale.Report.Gain.Carrier.Tier (Symmetric Respects)
open Chain.Scale.Report.Gain.Carrier.Spin (Admissible)
open Chain.Scale.Report.Gain.Carrier.Feedback (summed)
open scoped Classical

variable {A X : Type} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [NormedAddCommGroup X] [NormedSpace ℝ X] {s m N : ℕ} {q : ℕ → Letters A}
    {K : Channel (width m) A} {κ : ℝ}

def Works (β : Group3 →* Equiv.Perm A)
    (hc : Meet.Mixing.Interior K) (hκ : 0 < κ) (hq : ∀ i, Lower (q i) κ)
    (D : Detector A X) (hN : D.sites ⊆ box N) (hs : N ≤ s)
    (hh : ∀ i, Homogeneous (q i)) (R : ℕ)
    (ht : ∀ i < 2*R, K.push (q i) = q (i+1))
    (w : Solve q s X) (k j p t : ℕ) (d γ r C₁ C₂ C₃ : ℝ) : Prop :=
  ∀ {τ e : ℝ} {z : ℕ → Update.Layers A} {b : ℕ → Reverse.Row A s} {x : X},
    0 < τ → 2*d ≤ e →
    (∀ i ≤ 2*R, Admissible β (q i) p e (τ*discount γ (i-R)) (z i)) →
    (∀ i < 2*R, Reverse.Cost (q i) j t (τ*discount γ (i-R)) (b i)) →
    ‖x‖ ≤ τ →
    Reverse.Answer hc hκ hq D hN hs hh ht (fun i => summed (q i) (z i)) b x
      k (2*j) (t+1) d γ r (C₁*τ) (C₂*τ) (C₃*τ) (w z b x).1 (w z b x).2 ∧
    ∀ i ≤ 2*R, Update.Invariant β (canonical (positive (hq i) hκ) ((w z b x).1 i)) ∧
      Physical.Centered ((w z b x).1 i)

abbrev Solvers (q : ℕ → ℕ → Letters A) (S : ℕ → ℕ) (X : Type) := ∀ s, Solve (q s) (S s) X

structure Engine (l : Filter ℕ) (R : ℕ → ℕ) (β : Group3 →* Equiv.Perm A)
    (hc : Meet.Mixing.Interior K) (hκ : 0 < κ) {q : ℕ → ℕ → Letters A}
    (hq : ∀ s i, Lower (q s i) κ) (hh : ∀ s i, Homogeneous (q s i))
    (D : Detector A X) (hN : D.sites ⊆ box N) {S : ℕ → ℕ} (hs : ∀ s, N ≤ S s)
    (w : Solvers q S X) (r : ℝ) : Prop where
  rate : r ∈ Set.Ico (0:ℝ) 1
  respects : Respects β K
  symmetric : ∀ᶠ s in l, ∀ i, Symmetric β (q s i)
  price : ∀ k j : ℕ, 2 ≤ k → 2 ≤ j → ∃ p : ℕ, 2 ≤ p ∧ ∃ d₀ > (0:ℝ), ∃ γ₀ > (0:ℝ),
    ∀ d, 0 < d → d ≤ d₀ → ∀ γ ∈ Set.Ioo (0:ℝ) γ₀, ∀ t : ℕ, 4 ≤ t →
    ∃ C₁ > (0:ℝ), ∃ C₂ ≥ (0:ℝ), ∃ C₃ > (0:ℝ),
      ∀ᶠ s in l, ∃ ht, Works β hc hκ (hq s) D hN (hs s) (hh s) (R s) ht
        (w s) k j p t d γ r C₁ C₂ C₃

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Jet
end
