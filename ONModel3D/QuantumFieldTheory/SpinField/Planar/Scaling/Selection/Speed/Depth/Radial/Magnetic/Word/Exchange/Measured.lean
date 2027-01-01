module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange.Line
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange.Moment
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Survey.Load

/-! Evaluate the paid experiment in the normalized direction of the detector displacement. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange

open Filter Finset WordJet PowerSeries Reference Real
open Profile (Panel base)
open Meet (PositiveScale window depth)
open Meet.Mixing (mean)
open scoped Classical Topology

variable {A X : Type} [Fintype A] [MeasurableSpace A]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    {U : ℤ → Reference.Expansion ℕ A X}
    {ι : Type} {l : Filter ι} {a : ι → ℝ}
    {B C c L H γ : ℝ} {D : ℕ}

variable {b : ℕ} {K : Channel b A}
    {Y : Signal.Mark → ℕ × Finset Site} {m : Fin 2 → A → ℝ}
    {w : List Signal.Mark} {s j k d : ℕ} {p q : Letters A}
    {y : X} {z₀ z₁ α : ℝ}

def measured (K : Channel b A) (Y : Signal.Mark → ℕ × Finset Site)
    (m : Fin 2 → A → ℝ) (w : List Signal.Mark) (s j : ℕ)
    (p : Letters A) (y : X) (z₀ z₁ : ℝ) : Line A X :=
  ⟨Survey.panel K Y m w,s,-(j:ℤ),p,y,z₀,z₁⟩

local notation "T" => measured K Y m w s j p y z₀ z₁
local notation "G" => Profile.test U s (-(j:ℤ))

theorem direction (ha : 0 < α) (hy : ‖y‖ ≤ α) :
    ‖((√α)⁻¹)^2 • y‖ ≤ 1 := by
  rw [inv_pow,sq_sqrt ha.le,norm_smul,norm_of_nonneg (inv_pos.mpr ha).le,inv_mul_le_iff₀ ha,
    mul_one]
  exact hy

theorem measured_individual
    (hu : base ∘ Profile.test (S := Survey.sites K Y w) U s (-(j:ℤ)) =
      mean q (Survey.sites K Y w))
    (h : (T).Valid U)
    (hp : Survey.Paid K Y m w U s (-(j:ℤ)) q (((√α)⁻¹)^2 • y)
      (k+d) (Profile.degree (k+d)*(4*(k+d))) H) :
    ((T).table U h).Individual (√α)⁻¹ k d (multiple k d*H) := by
  exact individual _ k d (√α)⁻¹ y (Survey.paid K Y m w U s _ p q _ _ _ h.1 h.2 hu hp)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange
end
