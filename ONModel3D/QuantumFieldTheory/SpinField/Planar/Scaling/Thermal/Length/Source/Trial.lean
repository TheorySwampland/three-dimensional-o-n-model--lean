module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Source
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak.Peak

/-! Single-field tests on the ordinary physical graph. The original
clock table may be arbitrary off the intact neighborhood, including
at the field attachment site. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Source

open Arrival Critical Filter NonGaussian.Bridge StatisticalMechanics.PhaseDiagram
open NonGaussian (betaChi)

variable {β K : ℝ} {N L i : ℕ}

def Trial (hb : 0 ≤ β) (K : ℝ) (N L i : ℕ) : Prop :=
  let G := freeGraph hb (box N)
  ∀ q z, Linear.Clear q z (L*2^i) → ∀ a b : ↥(box N),
    ¬ cube z (L*2^i) a → ¬ cube z (L*2^i) b →
      Field G q a {b} (cube z (2^i)) (cube z (3*2^i)) (Weak.level β (2^i))
        (K * Linear.mean hb q a z (3*2^i))

theorem Trial.single (hb : β ∈ Set.Ioc 0 betaChi) (h : Trial hb.1.le K N L i) :
    Single hb.1.le K N L i := by
  intro q z hq a b ha hb'
  have he := (h q z hq a b ha hb').probe (Weak.level_pos hb (one_le_pow₀ one_le_two))
  rw [Weak.level_sq hb] at he
  exact he

/-- Only record radii at which the susceptibility divided by the
radius is large need a uniform field bound. -/
def Tests (D K R : ℝ) (L : ℕ) : Prop :=
  ∀ β, ∀ hb : β ∈ Set.Icc (betaChi/2) betaChi, ∀ i : ℕ, (2:ℝ)^i * m β ≤ D →
    Weak.Peak β i → R ≤ Weak.quotient β (2^i) →
      ∀ᶠ N in atTop, Trial (in_band hb).1.le K N L i

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Source
