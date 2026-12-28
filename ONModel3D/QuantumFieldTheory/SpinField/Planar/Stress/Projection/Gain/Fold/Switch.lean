module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Gain.Fold.Cone
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.PlanarAmplitude

/-!
# Independent actions at reflected pairs

Before the Gibbs tilt each pair admits one interchange and two
independent component signs. Every folded monomial transforms by a
single scalar under any choice of those actions.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Displacement.Fold

open Critical NonGaussian MeasureTheory Filter
open Shell (mirror mirror_nonneg)
open scoped Topology ENNReal


open Displacement.Odd

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {n r s m : ℕ}
    {X Y : Observable}


open Critical.AxialComparison (bySign)
open StatisticalMechanics StatisticalMechanics.PhaseDiagram

def half (x : Site) := if 0 ≤ x 0 then x else M x

theorem half_eq {x : Site} (h : 0 ≤ x 0) : half x = x := ite_eq_left h

@[simp] theorem half_M (x : Site) : half (M x) = half x := by
  by_cases hx : x 0 = 0
  · rw [M_fixed hx]
  unfold half
  rw [M_zero, M_M]
  split <;> split <;> first | rfl | omega

structure Switch where
  swap : Site → Bool
  sign : Site → Fin 2 → Bool

namespace Switch

variable (g : Switch)

def image (x : Site) := if g.swap (half x) then M x else x

theorem image_M (x : Site) : g.image (M x) = M (g.image x) := by
  simp only [image, half_M, M_M]
  split <;> simp

theorem image_image (x : Site) : g.image (g.image x) = x := by
  cases h : g.swap (half x) <;> simp [image, h]

theorem image_mem {x : Site} : g.image x ∈ box r ↔ x ∈ box r := by
  unfold image
  split
  · exact M_mem
  · rfl

def action (x : Site) : SpinSpace 2 ≃ₗᵢ[ℝ] SpinSpace 2 :=
  LinearIsometryEquiv.piLpCongrRight 2 fun i => bySign (g.sign (half x) i)

def coefficient (x : Site) (i : Fin 2) : ℝ := if g.sign (half x) i then 1 else -1

def apply (ω : SpinConfiguration 2) (x : Site) := rotateSpin (g.action x) (ω (g.image x))

theorem apply_leg (ω : SpinConfiguration 2) (i : Fin 2) (x : Site) :
    leg i x (g.apply ω) = g.coefficient x i * leg i (g.image x) ω := by
  change bySign (g.sign (half x) i) _ = _
  cases h : g.sign (half x) i <;> simp [coefficient, h, bySign, leg] <;> rfl

theorem apply_plus (ω : SpinConfiguration 2) (i : Fin 2) (x : Site) :
    plus i x (g.apply ω) = g.coefficient x i * plus i x ω := by
  have he : g.coefficient (M x) i = g.coefficient x i := by simp [coefficient]
  rw [plus, Pi.add_apply, g.apply_leg, g.apply_leg, he, ← mul_add, g.image_M]
  cases h : g.swap (half x) <;> simp [image, h, add_comm]

theorem apply_minus (ω : SpinConfiguration 2) (i : Fin 2) (x : Site) :
    minus i x (g.apply ω) =
      (if g.swap (half x) then -g.coefficient x i else g.coefficient x i) * minus i x ω := by
  have he : g.coefficient (M x) i = g.coefficient x i := by simp [coefficient]
  unfold minus
  split <;> rw [Pi.sub_apply, Pi.sub_apply, g.apply_leg, g.apply_leg, he, g.image_M]
  all_goals
    cases h : g.swap (half x) <;> simp [image, h] <;> ring

def stage (n : ℕ) (ω : SpinConfiguration 2) (x : Site) :=
  if x ∈ box n then g.apply ω x else ω x

theorem stage_plus (n : ℕ) (ω : SpinConfiguration 2) (i : Fin 2) (x : Site) :
    plus i x (g.stage n ω) = (if x ∈ box n then g.coefficient x i else 1) * plus i x ω := by
  by_cases h : x ∈ box n
  · rw [ite_eq_left h, ← g.apply_plus]
    simp [plus, leg, stage, M_mem, h]
  · simp [plus, leg, stage, M_mem, h]

theorem stage_minus (n : ℕ) (ω : SpinConfiguration 2) (i : Fin 2) (x : Site) :
    minus i x (g.stage n ω) =
      (if x ∈ box n then (if g.swap (half x) then -g.coefficient x i else g.coefficient x i)
      else 1) * minus i x ω := by
  by_cases h : x ∈ box n
  · rw [ite_eq_left h, ← g.apply_minus]
    unfold minus
    split <;> simp [leg, stage, M_mem, h]
  · unfold minus
    split <;> simp [leg, stage, M_mem, h]

end Switch

theorem Monomial.stage (h : Monomial X) (g : Switch) (n : ℕ) :
    ∃ c : ℝ, ∀ ω : SpinConfiguration 2, X (g.stage n ω) = c * X ω := by
  induction h with
  | one => exact ⟨1, fun _ => (one_mul _).symm⟩
  | plus i x _ => exact ⟨_, fun ω => g.stage_plus n ω i x⟩
  | minus i x _ => exact ⟨_, fun ω => g.stage_minus n ω i x⟩
  | mul _ _ hf hg =>
    obtain ⟨a,ha⟩ := hf
    obtain ⟨b,hb⟩ := hg
    exact ⟨a*b, fun ω => by rw [Pi.mul_apply, Pi.mul_apply, ha, hb, mul_mul_mul_comm]⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Displacement.Fold
end
