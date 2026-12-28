module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tier.Parallel

/-! # The residual cubic action on an integral-spin primary

Coordinate mirrors commute with one another. The reference face
diagonal commutes with the third coordinate mirror. The other face
diagonals lie in the same signed-permutation orbit. Thus every residual
mirror is the same involution, and every proper rotation acts solely
through the flux representation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Tier

open MeasureTheory Filter Set
open scoped Topology InnerProductSpace

def diagonal (i j : Fin 3) (d : ℝ) : Space :=
  (Real.sqrt 2)⁻¹ • (basis i + d • basis j)

/-- Normals generating the reflection group of the cube. -/
inductive CubicNormal : Space → Prop
  | axis (i : Fin 3) : CubicNormal (basis i)
  | face (i j : Fin 3) (h : i ≠ j) (d : ℝ) (hd : d = 1 ∨ d = -1) :
      CubicNormal (diagonal i j d)

variable {W : Type} [AddCommGroup W] [Module ℝ W] {m : ℕ} {q : ℝ}
    {p : Primary m q W} {c : Part} {a b : Space}

/-- The commutation and conjugation rules of the residual representation
and the half-turn identities for integral flux spin. -/
structure Cubic (p : Primary m q W) : Prop where
  integral : (-1:ℝ)^m = 1
  axes : ∀ i j B, p.C (basis i) (p.C (basis j) B) = p.C (basis j) (p.C (basis i) B)
  plane : ∀ B, p.C (basis 2) (p.C face B) = p.C face (p.C (basis 2) B)
  transport : ∀ (i j : Fin 3), i ≠ j → ∀ d : ℝ, d = 1 ∨ d = -1 →
    ∃ U : W ≃ₗ[ℝ] W, ∀ B,
      U (p.C (basis 0) B) = p.C (basis i) (U B) ∧ U (p.C face B) = p.C (diagonal i j d) (U B)
  turn : ∀ a, CubicNormal a → ∀ B, p.S a (p.S a B) = B
  central : ∀ B, p.S (basis 0) (p.S (basis 1) (p.S (basis 2) B)) = B
  commute : ∀ a, CubicNormal a → ∀ B,
    p.C (basis 0) (p.S a B) = p.S a (p.C (basis 0) B)

namespace Cubic

theorem axis_eq (h : Cubic p) (hq : q < 3/2) (i : Fin 3) :
    p.C (basis i) = p.C (basis 0) :=
  p.equal_of_commute h.integral hq _ (.coord 0) (h.axes i 0)

theorem face_eq (h : Cubic p) (hq : q < 3/2) : p.C face = p.C (basis 0) :=
  (p.equal_of_commute h.integral hq 2 .diagonal h.plane).symm.trans (h.axis_eq hq 2)

theorem common (h : Cubic p) (hq : q < 3/2) (ha : CubicNormal a) :
    p.C a = p.C (basis 0) := by
  cases ha with
  | axis i => exact h.axis_eq hq i
  | face i j hij d hd =>
    obtain ⟨U,hU⟩ := h.transport i j hij d hd
    ext x
    obtain ⟨B,rfl⟩ := U.surjective x
    rw [← (hU B).2, h.face_eq hq, (hU B).1, h.axis_eq hq i]

theorem mirror (h : Cubic p) (hq : q < 3/2) (ha : CubicNormal a) (x : W) :
    p.J a x = p.S a (p.C (basis 0) x) := by
  rw [← h.common hq ha, p.C_apply, h.turn a ha]

theorem proper (h : Cubic p) (hq : q < 3/2)
    (ha : CubicNormal a) (hb : CubicNormal b) (x : W) :
    p.J a (p.J b x) = p.S a (p.S b x) := by
  rw [h.mirror hq ha, h.mirror hq hb, h.commute b hb, p.C_squared (.coord 0),
    h.integral, one_smul]

theorem inversion (h : Cubic p) (hq : q < 3/2) (x : W) :
    p.J (basis 0) (p.J (basis 1) (p.J (basis 2) x)) = p.C (basis 0) x := by
  rw [h.proper hq (.axis 0) (.axis 1), h.mirror hq (.axis 2), h.central]

theorem aligned (h : Cubic p) (hq : q < 3/2) {x : W} (hx : Aligned p.J c x) :
    p.C (basis 0) x = x := by
  rw [← h.inversion hq, hx.third, hx.second, map_smul, hx.first]
  cases c <;> simp [sign]

theorem acts (h : Cubic p) (hq : q < 3/2) {x : W} (hx : p.C (basis 0) x = x)
    (ha : CubicNormal a) : p.J a x = p.S a x := by
  rw [h.mirror hq ha, hx]

theorem stable (h : Cubic p) {x : W} (hx : p.C (basis 0) x = x) (ha : CubicNormal a) :
    p.C (basis 0) (p.S a x) = p.S a x := by
  rw [h.commute _ ha, hx]

end Cubic

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Tier
end
