module

public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Pairing.Definition
public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Direction.Sign
import ONModel3D.QuantumFieldTheory.SpinField.Critical.ContactShell

/-! Spin reversal and spatial reflection of the actual two magnetic legs.
The full spin reversal changes both coordinates of every spin. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Pairing

open Direction Synchronous QuantumFieldTheory.SpinField.Critical
open QFTInfra.LatticeMaximalCorrelation (axisReflection)

private theorem turn (d : Fin 3) (s : ℕ) :
    axisReflection d 0 (Pi.single d (s:ℤ)) = -Pi.single d (s:ℤ) ∧
    axisReflection d 0 (-(Pi.single d (s:ℤ))) = Pi.single d (s:ℤ) := by
  constructor <;> funext i <;> by_cases hi : i = d <;> simp [axisReflection, hi]

variable {d : Fin 3} {s r : ℕ} {X : Reading} {o : Bool}

theorem signed (ν : Law) (c : ℝ) (k : Fin 2)
    (hs : ∀ σ τ : SpinConfiguration 2, (∀ x, (τ x).val = -(σ x).val) → X τ = X σ)
    (ht : o = true → ∀ σ, X (σ ∘ axisReflection d 0) = X σ) :
    Signed o d (arm ν X d s o c k) := by
  constructor
  · intro σ τ h
    have hv (u : Site) : (τ u).val k = -(σ u).val k := by rw [h]; rfl
    cases o <;> simp only [arm_apply, hs σ τ h, hv, Bool.false_eq_true,
      ite_false, ite_true] <;> ring
  · intro ho σ
    subst o
    simp only [arm_apply, ht rfl σ, ite_true, Function.comp_apply, (turn d s).1, (turn d s).2]
    ring

theorem site_mem (d : Fin 3) (hs : s ≤ r) :
    (Pi.single d (s:ℤ) : Site) ∈ box r ∧ (-(Pi.single d (s:ℤ)) : Site) ∈ box r := by
  rw [mem_box_norm, mem_box_norm, norm_neg]
  have h : ‖(Pi.single d (s:ℤ) : Site)‖ ≤ (r:ℝ) := by
    rw [pi_norm_le_iff_of_nonneg (Nat.cast_nonneg _)]
    intro i
    by_cases hi : i = d
    · simpa [hi] using (Nat.cast_le (α := ℝ)).mpr hs
    simp [hi]
  exact ⟨h,h⟩

theorem arm_depends (ν : Law) (c : ℝ) (k : Fin 2)
    (hX : DependsOn X (box r : Set Site)) (hs : s ≤ r) :
    DependsOn (arm ν X d s o c k) (box r : Set Site) := by
  intro σ τ h
  simp only [arm_apply, hX h, h _ (site_mem d hs).1, h _ (site_mem d hs).2]

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Pairing
