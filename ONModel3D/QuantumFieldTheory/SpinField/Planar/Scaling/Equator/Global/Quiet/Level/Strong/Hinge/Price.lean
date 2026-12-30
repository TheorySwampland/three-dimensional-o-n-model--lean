module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Strong.Hinge.Balance
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Strong.Hinge.Display
import Mathlib.Tactic.Ring

/-! The integrated small-frame estimate in spherical curvature.
The multiplicative constant and all geometric parameters are chosen
before the exponent that specifies the lattice separation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Strong.Hinge

open Filter Set Real
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Modular.Inclusion (Ground)

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {ξ : ℝ → H} {F : ℝ → ℝ} {Δ : ℝ}
    {x : H} {M : Set ℂ → VonNeumannAlgebra H} {l w l₀ ρ δ C : ℝ}

/-- Curvature a gives the displayed condition score > 0. -/
def Priced (x : H) (M : Set ℂ → VonNeumannAlgebra H) (l₀ δ C : ℝ) : Prop :=
  ∀ l ∈ Ioc 0 l₀, ∀ w : ℝ, 0 < w → w ≤ δ*l^2 →
    Average (Paid x M l w) (C*(w/l^2 * log (l/w)))

def Integrated (G : Ground H) (ξ : ℝ → H) (_ : ℝ → ℝ) (Δ : ℝ) : Prop :=
  ∃ l₀ δ C : ℝ, 0 < l₀ ∧ 0 < δ ∧ 0 < C ∧
    ∀ τ ∈ Ioo (0:ℝ) 1, ∀ᶠ T : ℝ in atTop,
      let m := T^(1/(3-Δ))
      let b := m^(-τ)
      Priced (ξ T) (planeNet G.net) l₀ δ (C*(m*b)^36)

def target (x : H) (M : Set ℂ → VonNeumannAlgebra H) (l w u d : ℝ) : Prop :=
  0 ≤ d ∧ Paid x M l w (-u) d

theorem priced (g : Sweep (target x M) ρ δ l₀ C) (h : Reserve (target x M) δ l₀) :
    Priced x M l₀ δ (3*C) := by
  intro l hl w hw hu
  obtain ⟨β,hm,hi,hp,hb,ha⟩ := (g.price h hl hw hu).reverse
  refine ⟨β,hm,hi,hp,hb,?_⟩
  filter_upwards [ha] with u ha' hz
  simpa only [neg_neg] using (ha' hz).2

theorem integrated (hl : 0 < l₀) (hδ : 0 < δ) (hc : 0 < C)
    (h : ∀ τ ∈ Ioo (0:ℝ) 1, ∀ᶠ T : ℝ in atTop,
      let m := T^(1/(3-Δ))
      let b := m^(-τ)
      Sweep (target (ξ T) (planeNet G.net)) ρ δ l₀ (C*(m*b)^36) ∧
        Reserve (target (ξ T) (planeNet G.net)) δ l₀) :
    Integrated G ξ F Δ := by
  refine ⟨l₀,δ,3*C,hl,hδ,mul_pos (by norm_num) hc,fun τ hτ => ?_⟩
  filter_upwards [h τ hτ] with T hT
  intro m b
  rw [mul_assoc]
  exact priced hT.1 hT.2

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Strong.Hinge
end
