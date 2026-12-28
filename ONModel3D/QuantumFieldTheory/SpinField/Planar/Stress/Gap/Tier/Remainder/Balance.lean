module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tier.Remainder.Center
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tower.Pair.Map

/-! # From coordinate charges to the two-point Ward identities

The vanishing total charge is extended only inside the finite span
of the given velocities. The centered velocity on the first slot is
then evaluated using its constant, linear and quadratic parts. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Tier

open MeasureTheory Filter Set
open Grading (Action Form)
open scoped Topology InnerProductSpace

open Critical QFTInfra.Foundation
open Critical.Interaction hiding radius

namespace Ward

open Coordinate Velocity

variable {E : Type} [AddCommGroup E] [Module ℝ E] {A : Action E} {G : Space → Form E}
    {f g : (Point 2 → Point 2) →ₗ[ℝ] ℝ} {l : E →ₗ[ℝ] ℝ} {x : E} {z : Space}

private theorem decompose (v : Space) :
    v = v 0 • basis 0 + v 1 • basis 1 + v 2 • basis 2 := by
  ext i
  fin_cases i <;> simp [basis]

private theorem expand (X : Space →ₗ[ℝ] (Point 2 → Point 2))
    (m : Fin 3 → Velocity) (hm : ∀ i, X (basis i) = (m i).field)
    (v : Space) (f : (Point 2 → Point 2) →ₗ[ℝ] ℝ) :
    f (X v) = v 0 • f (m 0).field + v 1 • f (m 1).field + v 2 • f (m 2).field := by
  conv_lhs => rw [decompose v]
  simp only [map_add,map_smul,hm]

private theorem moves (X : Space →ₗ[ℝ] (Point 2 → Point 2))
    (m : Fin 3 → Velocity) (hm : ∀ i, X (basis i) = (m i).field)
    (h : ∀ v : Velocity, f (fun w => v.field (w-z.ofLp)) + g v.field = 0)
    (v : Space) : f (Velocity.center z (X v)) + g (X v) = 0 := by
  let F := f.comp (Velocity.center z) + g
  have hf (i) : F (m i).field = 0 := h (m i)
  change F (X v) = 0
  rw [expand X m hm v F]
  simp only [hf,smul_zero,add_zero]

private theorem evaluate_shift (h : ∀ v : Velocity, f v.field = l (v.act A x)) (v : Space) :
    f (displacement v) = l (shift A v x) := by
  rw [expand displacement P displacement_basis]
  simp only [h,act,shift,LinearMap.add_apply,LinearMap.smul_apply,map_smul,map_add]

private theorem evaluate_angular (h : ∀ v : Velocity, f v.field = l (v.act A x)) (v : Space) :
    f (Velocity.angular v) = l (along A v x) := by
  have he (i : Fin 3) : (rotations i).act A = A.T i := by fin_cases i <;> rfl
  rw [expand Velocity.angular rotations angular_basis]
  simp only [h,he,Coordinate.along,LinearMap.add_apply,LinearMap.smul_apply,map_smul,map_add]

private theorem evaluate_special (h : ∀ v : Velocity, f v.field = l (v.act A x)) (v : Space) :
    f (special v) = l (lower A v x) := by
  rw [expand special K special_basis]
  simp only [h,act,lower,LinearMap.add_apply,LinearMap.smul_apply,map_smul,map_add]

private theorem shift_center (h : ∀ v : Velocity, f v.field = l (v.act A x)) (z : Space) :
    f (Velocity.center z D.field) = l (A.D x + shift A z x) := by
  rw [center_dilation,map_add,evaluate_shift h,h,map_add]
  rfl

private theorem angular_center (h : ∀ v : Velocity, f v.field = l (v.act A x)) (z u : Space) :
    f (Velocity.center z (Velocity.angular u)) = l (spinAt A z u x) := by
  rw [center_angular,map_add,evaluate_angular h,evaluate_shift h,spinAt,map_add]

private theorem special_center (h : ∀ v : Velocity, f v.field = l (v.act A x)) (z b : Space) :
    f (Velocity.center z (special b)) = l (lowerAt A z b x) := by
  rw [center_special,map_add,map_add,map_add,map_smul,map_smul,
    evaluate_special h,evaluate_angular h,evaluate_shift h,h]
  simp only [act,quadratic,lowerAt,map_add,map_smul]

namespace Balanced

theorem total (h : Balanced A G) : Total A G where
  rotation z hz u x y := by
    obtain ⟨f,g,hf,hg,h₀⟩ := h z hz x y
    have hf' : ∀ v : Velocity, f v.field = (G z).flip y (v.act A x) := hf
    have he := moves Velocity.angular rotations angular_basis (z := z) h₀ u
    rw [angular_center hf',evaluate_angular hg] at he
    exact he
  special z hz b x y := by
    obtain ⟨f,g,hf,hg,h₀⟩ := h z hz x y
    have hf' : ∀ v : Velocity, f v.field = (G z).flip y (v.act A x) := hf
    have he := moves Velocity.special K special_basis (z := z) h₀ b
    rw [special_center hf',evaluate_special hg] at he
    exact he

theorem dilate (h : Balanced A G) (z : Space) (hz : z ≠ 0) (x y : E) :
    G z (A.D x + shift A z x) y + G z x (A.D y) = 0 := by
  obtain ⟨f,g,hf,hg,h₀⟩ := h z hz x y
  have hf' : ∀ v : Velocity, f v.field = (G z).flip y (v.act A x) := hf
  have he : f (Velocity.center z D.field) + g D.field = 0 := h₀ D
  rw [shift_center hf',hg] at he
  exact he

theorem translate (h : Balanced A G) (z : Space) (hz : z ≠ 0) (i : Fin 3) (x y : E) :
    G z (A.P i x) y = -G z x (A.P i y) := by
  obtain ⟨f,g,hf,hg,h₀⟩ := h z hz x y
  have he : f (P i).field + g (P i).field = 0 := h₀ (P i)
  rw [hf,hg] at he
  exact eq_neg_of_add_eq_zero_left he

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {ω : Spacing → Spacing}
    {n : ℕ → ℕ} {P : Tower.System ν ω n E}
    {R : Tower.Readings P} {B : Action P.carrier}

theorem flow (h : Balanced B R.G) (S : Tower.Symmetry P) (hc : R.Complete) :
    Flow B R.G (hc.D S) where
  toTotal := h.total
  separate := R.separated S
  exchange z _ := R.swap z
  dilate := h.dilate
  translate := h.translate
  derivative := hc.line S

end Balanced
end Ward

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Tier
end
