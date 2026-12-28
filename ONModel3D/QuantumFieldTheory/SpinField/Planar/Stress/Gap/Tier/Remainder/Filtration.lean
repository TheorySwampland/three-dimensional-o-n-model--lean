module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tier.Remainder.Balance
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tier.Remainder.Bracket
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tier.Remainder.Mirror
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tier.Remainder.Axis
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Class.Plane

/-! # The invisible cubic level on the separated quotient

A degree estimate for each of the finitely many velocities, actual
lattice covariance, the total flux and its commutator, and existence
of geometric derivatives suffice. All plane and rotation data are
obtained on the same quotient as the original readings. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Tier

open MeasureTheory Filter Set
open Grading (Action Form)
open scoped Topology InnerProductSpace

open Critical NonGaussian QFTInfra.Foundation
open Critical.Interaction hiding radius

namespace Ward

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {ω : Spacing → Spacing}
    {n : ℕ → ℕ} {E : Type} [AddCommGroup E] [Module ℝ E] {P : Tower.System ν ω n E}

structure Filtration (R : Tower.Readings P) (S : Tower.Symmetry P)
    (A : Action P.carrier) : Prop where
  degree : ∀ v : Velocity, ∀ p x, x ∈ P.quotient.space p →
    v.act A x ∈ P.quotient.space (p+1-v.degree)
  covariant : Covariant A S
  balanced : Balanced A R.G
  bracket : Bracket A R.G
  complete : R.Complete

namespace Filtration

variable {R : Tower.Readings P} {S : Tower.Symmetry P} {A : Action P.carrier}
    (h : Filtration R S A)

include h in
theorem law : A.Law := h.bracket.law S

theorem flow : Flow A R.G (h.complete.D S) := h.balanced.flow S h.complete

include h in
theorem rotate (i : Fin 3) (p : ℝ) (x : P.carrier) (hx : x ∈ P.quotient.space p) :
    A.T i x ∈ P.quotient.space p := by
  have he := h.degree (.M (i+1) (i+2)) p x hx
  have hi : A.M (i+1) (i+2) = A.T i := by fin_cases i <;> rfl
  simpa only [Velocity.degree,Velocity.act,hi,Nat.cast_one,add_sub_cancel_right] using he

include h in
theorem lower (i : Fin 3) (p : ℝ) (x : P.carrier) (hx : x ∈ P.quotient.space p) :
    A.K i x ∈ P.quotient.space (p-1) := by
  have he := h.degree (.K i) p x hx
  rw [Velocity.degree,show p+1-↑(2:ℕ) = p-1 by push_cast; ring] at he
  exact he

theorem raise (i : Fin 3) (x : P.carrier) (hx : x ∈ P.quotient.space 3) :
    (h.complete.D S i - A.P i) x ∈ P.quotient.space 4 := by
  rw [LinearMap.sub_apply]
  apply (P.quotient.space 4).sub_mem
  · simpa only [show (3:ℝ)+1 = 4 by norm_num] using h.complete.degree S i x hx
  simpa only [Velocity.act,Velocity.degree,Nat.cast_zero,sub_zero,
    show (3:ℝ)+1 = 4 by norm_num] using h.degree (.P i) 3 x hx

def level : Class.Level ν ω n P.carrier where
  act := A
  law := h.law
  H := P.quotient.plane
  residual := h.complete.D S 2 - A.P 2
  heat := h.flow.heat R S h.law h.covariant.vertical
  upper := P.quotient.space 3
  lower := P.quotient.space 2
  top := P.quotient.model 3
  bottom := P.quotient.model 2
  quiet x := P.quotient.invisible x
  quietLower x := P.quotient.invisible x
  singlet x := P.quotient.singlet x
  reflected x := Tower.reflected_singlet (P.quotient.singlet x)
  dilate x hx := by
    simpa only [Velocity.act,Velocity.degree,Nat.cast_one,add_sub_cancel_right]
      using h.degree .D 3 x hx
  rotate i := h.rotate i 3
  descent i x hx := by
    simpa only [show (3:ℝ)-1 = 2 by norm_num] using h.lower i 3 x hx
  J := S.J
  mirror a _ := S.stable a
  mirrorD a _ := h.covariant.scale (Tower.planeMotion a)
  mirrorSpin a _ := h.covariant.casimir (Tower.planeMotion a)

def tower : Class.Tower h.level where
  space := P.quotient.space
  model := P.quotient.model
  covers := P.quotient.covers
  lower := h.lower
  tangent := (h.flow.plane R S h.law h.covariant.vertical).tangent

include h in
theorem radial : ∃ B, A.Radial B :=
  h.tower.radial P.free R.twist R.growing

include h in
theorem levels : A.Levels P.quotient.space :=
  ⟨fun p hp => Class.negative (P.quotient.model p) P.free R.twist R.growing h.level.heat hp,
    h.lower⟩

include h in
/-- A flux eigenvalue lies between zero and the prediction degree, with
a gap above the zero eigenspace. -/
theorem energy {p d : ℝ} {x : P.carrier} (hx : x ≠ 0)
    (hp : x ∈ P.quotient.space p) (hd : A.D x = d • x) :
    (d = 0 ∨ 1/2 ≤ d) ∧ d ≤ p := by
  obtain ⟨B,hB⟩ := h.radial
  refine ⟨hB.energy_floor h.law h.levels hx hp hd, h.levels.energy_upper h.law ?_ hx hp hd⟩
  intro q e y hy he hn
  exact h.level.heat.degree_le he hn
    ((P.quotient.model q).growth P.free R.twist R.growing ⟨y,hy⟩)

variable {m : ℕ} {d : ℝ}

def raw (hm : m ≤ 4) : Raw A (P.quotient.space 3) S.J P.quotient.plane m d :=
  h.flow.raw R S (h.covariant.orbit R h.law h.radial.choose_spec hm h.rotate)
    h.covariant.orient h.covariant.shift_mirror h.raise

def system (hm : m ≤ 4) (hd : d ≤ 3) :
    Residual A (P.quotient.space 3) S.J P.quotient.plane m d :=
  (h.raw hm).residual h.level.heat hd fun x hx =>
    (P.quotient.model 3).growth P.free R.twist R.growing ⟨x,hx.1⟩

theorem residual {c : Part} (x : h.level.upper) (d : ℝ) (m : ℕ)
    (he : Aligned h.level.J c (x : P.carrier)) (hp : h.level.act.Primary d x)
    (hs : h.level.act.Spin m x) (hd : d ≤ 3) :
    Nonempty (Residual h.level.act h.level.upper h.level.J h.level.H m d) := by
  obtain ⟨B,hB⟩ := h.radial
  exact ⟨h.system (hB.spin_ceiling h.law hp he.ne hs hd) hd⟩

theorem translation {x : P.carrier} (hx : x ∈ sector A (P.quotient.space 3) 4 3)
    (u : Space) : physical (h.complete.D S) u x = shift A u x :=
  all_directions R S (h.system (m := 4) le_rfl (d := 3) le_rfl) rfl rfl hx u

theorem coordinate {x : P.carrier} (hx : x ∈ sector A (P.quotient.space 3) 4 3)
    (i : Fin 3) : h.complete.D S i x = A.P i x := by
  simpa only [physical_basis,shift_basis] using h.translation hx (basis i)

end Filtration
end Ward

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Tier
end
