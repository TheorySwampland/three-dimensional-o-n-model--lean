module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Setup
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Log.Additive

/-! Read each increment beyond its own threshold. Only finitely many
lengths have to be read together when bounding the additive defect.
The resulting slope therefore has a uniform error without a uniform
starting index. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Log

open Filter

variable {u : ℕ → ℝ}

/-- Subtracting a fixed terminal block supplies the missing short lengths. -/
private theorem all_lengths (h : Profile u) :
    ∃ (s : ℕ → ℝ) (D : ℝ), 0 ≤ D ∧
      ∀ m : ℕ, ∀ᶠ i in atTop, |u (i+m) - u i - s m| ≤ D := by
  obtain ⟨C,l,hC,hs⟩ := h
  obtain ⟨b,hb⟩ := hs l le_rfl
  choose a ha using fun m => hs (m+l) (Nat.le_add_left l m)
  refine ⟨fun m => a m - b,2*C,by positivity,fun m => ?_⟩
  filter_upwards [ha m,(tendsto_add_atTop_nat m).eventually hb] with i h₁ h₂
  rw [← Nat.add_assoc] at h₁
  rw [abs_le] at h₁ h₂ ⊢
  constructor <;> linarith only [h₁.1,h₁.2,h₂.1,h₂.2]

private theorem defect {s : ℕ → ℝ} {D : ℝ}
    (h : ∀ m : ℕ, ∀ᶠ i in atTop, |u (i+m) - u i - s m| ≤ D) (m n : ℕ) :
    |s (m+n) - s m - s n| ≤ 3*D := by
  obtain ⟨i,h₁,h₂,h₃⟩ := ((h (m+n)).and
    ((h m).and ((tendsto_add_atTop_nat m).eventually (h n)))).exists
  rw [← Nat.add_assoc] at h₁
  rw [abs_le] at h₁ h₂ h₃ ⊢
  constructor <;> linarith only [h₁.1,h₁.2,h₂.1,h₂.2,h₃.1,h₃.2]

theorem Profile.fixed (h : Profile u) : ∃ p : ℝ, Fixed u p := by
  obtain ⟨s,D,hD,hs⟩ := all_lengths h
  obtain ⟨p,hp⟩ := slope_of_defect (defect hs)
  refine ⟨p,D + 3*D,by positivity,fun m => ?_⟩
  filter_upwards [hs m] with i hi
  exact (abs_sub_le _ (s m) _).trans (add_le_add hi (hp m))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Log
