module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange.Cost.Account
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange.Cost.Leg
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Expense.Depth
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Wedge.Window
import Mathlib.Tactic.Positivity

/-! The two test radii and the desired error exponent are chosen before the word, the observation depth, and the actual physical sensor. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange.Window

open Critical Filter Finset Real TreeJet WordJet PowerSeries Reference
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Equator.Window.Ramp.Budget.Plan.Scale (State Growth)
open Recovery.Letter.Restart.Symmetry (Group3)
open Expense (StateSpace)
open scoped Classical Topology

variable {ν : State} {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {m k : ℕ} {K : Channel (width m) A}
    {ξ C₃ c : ℝ}

def Project (hc : Meet.Mixing.Interior K) (β : Group3 →* Equiv.Perm A)
    (p : Cost.Rate k) (price : Expense.Price ν m p.high) (Z σ : ℝ) (j : ℕ) :=
  ∀ V : ℕ, ∀ Q : Model (StateSpace A m j),
    Expense.Stage price hc β j k V (p.r j) (p.τ j) Q →
    StableLaw K (Layout.budget m 1) j k (p.r j) (Wedge.tolerance k) (p.τ j) Q →
    Wedge.Projection price hc β j k V (p.r j) p.power Z (Real.log (width m)/2) σ Q

theorem choose (hc : Meet.Mixing.Interior K) (hm : 1 < width m)
    (ha : Growth ν ξ C₃) (h₀ : 0 < c)
    (β : Group3 →* Equiv.Perm A) (mark : Fin 2 → A → ℝ) (k : ℕ) (ρ : Spacing)
    (a H B : ℝ) :
    ∃ H₀ > (0:ℝ), Cost.Relative ν H₀ ∧ ∃ Z ≥ (1:ℝ), (∀ i z, |mark i z| ≤ Z) ∧
    ∃ p : Cost.Rate k, ∃ price : Expense.Price ν m p.high, ∃ σ : ℝ,
      Expense.exponent C₃ a (2*Z) m ≤ p.cap ∧
      ∀ᶠ j : ℕ in atTop, Cost.Account p j σ c B Z H (Cost.ratio C₃ H₀ a ρ) ∧
        Project hc β p price Z σ (j+1) := by
  obtain ⟨H₀,hH,hrel⟩ := Cost.relative ha
  obtain ⟨Z,hZ,hz⟩ := Expense.marker_bound mark
  have hl : 0 < Real.log (width m)/2 := half_pos (Real.log_pos (Nat.one_lt_cast.mpr hm))
  obtain ⟨ε,hε,σ,hσ,hu⟩ := Wedge.uniform ha k hl hc β
  obtain ⟨p,hp,hp',h₁,h₂,h₃⟩ := Cost.Rate.choose k m (Expense.exponent C₃ a (2*Z) m)
    hε hσ h₀
  obtain ⟨price⟩ := Expense.price ha hm p.positive
  refine ⟨H₀,hH,hrel,Z,hZ,hz,p,price,σ,h₂,?_⟩
  filter_upwards [Cost.account p hp' h₁ B Z H (Cost.ratio C₃ H₀ a ρ),
    (tendsto_add_atTop_nat 1).eventually (hu p.high hp price Z (zero_le_one.trans hZ))]
    with j hj ht
  exact ⟨hj,fun V Q => ht p.power h₃ V _ (exp_pos _) Q⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange.Window
end
