module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Profile.Cylinder
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Arm.Ordinary

/-! One finite terminal experiment supplies the full record mass, each
marginal, the marked numerator, and an independent reference pair. The
ordinary series only uses the chosen source. A second real law is carried
for comparison on the very same atoms. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Profile

open Finset Filter WordJet PowerSeries Arm
open scoped Topology Classical

variable {A X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

structure Panel (A : Type) where
  sites : Finset Site
  Ω : Type
  I : Type
  atoms : Finset Ω
  legs : Finset I
  joint : Ω → (↥sites → A) → ℝ
  marginal : Ω → I → (↥sites → A) → ℝ
  marked : Ω → I → (↥sites → A) → ℝ
  pair : I → (↥sites → A) → ℝ

def base (p : X → Direction) : ℝ := coeff 0 (p 0)

def unitSeries (p : X → Direction) (x : X) : Direction :=
  if base p = 0 then 1 else C (base p)⁻¹ * p x

theorem unit_graded {p : X → Direction} (h : Graded p) :
    Graded (unitSeries p) := by
  unfold unitSeries
  by_cases he : base p = 0
  · simp only [ite_eq_left he]
    exact Graded.one
  simp only [ite_eq_right he]
  exact (Graded.constant _).mul h

theorem unit_zero {p : X → Direction} (h : Graded p) (x : X) :
    coeff 0 (unitSeries p x) = 1 := by
  rw [unitSeries]
  split
  · simp
  rename_i hp
  rw [coeff_C_mul,coeff_zero_eq_constantCoeff_apply,h.fixed,← coeff_zero_eq_constantCoeff_apply]
  exact inv_mul_cancel₀ hp

namespace Panel

variable (T : Panel A)

abbrev Test := (↥T.sites → A) → ℝ

structure Positive (q : T.Test → ℝ) : Prop where
  joint : ∀ o ∈ T.atoms, 0 < q (T.joint o)
  margin : ∀ o i, 0 < q (T.marginal o i)
  pair : ∀ i, 0 < q (T.pair i)

variable (g : T.Test → X → Direction) (u : T.Test → ℝ)

def scale (o : T.Ω) (i : T.I) : ℝ :=
  (base (g (T.marginal o i)) * Real.sqrt (base (g (T.pair i))))⁻¹

def input (hg : ∀ f, Graded (g f)) (hq : T.Positive (base ∘ g)) (hu : T.Positive u)
    (o : T.Ω) (i : T.I) (x : X) : Input where
  density := unitSeries (g (T.marginal o i)) x
  pair := unitSeries (g (T.pair i)) x
  marked := C (T.scale g o i) * g (T.marked o i) x
  mass := (base (g (T.marginal o i)))⁻¹ * u (T.marginal o i)
  reference := (base (g (T.pair i)))⁻¹ * u (T.pair i)
  numerator := T.scale g o i * u (T.marked o i)
  density_zero := unit_zero (hg _) x
  pair_zero := unit_zero (hg _) x
  reference_pos := mul_pos (inv_pos.mpr (hq.pair i)) (hu.pair i)
  supported := fun he => False.elim ((mul_pos (inv_pos.mpr (hq.margin o i)) (hu.margin o i)).ne' he)

def ordinary (hg : ∀ f, Graded (g f)) (hq : T.Positive (base ∘ g)) (hu : T.Positive u) :
    Ordinary X where
  Ω := T.Ω
  I := T.I
  atoms := T.atoms
  legs := T.legs
  p o := u (T.joint o)
  q o := base (g (T.joint o))
  density o := unitSeries (g (T.joint o))
  input := T.input g u hg hq hu
  left o ho := (hu.joint o ho).le
  right o ho := (hq.joint o ho).le
  normalized _ _ := unit_zero (hg _)
  law _ _ := unit_graded (hg _)
  marginal _ _ _ _ := unit_graded (hg _)
  marked _ _ _ _ := (Graded.constant _).mul (hg _)
  pair _ _ _ _ := unit_graded (hg _)

def leg (o : T.Ω) (i : T.I) (x : X) : Direction :=
  (unitSeries (g (T.marginal o i)) x * referenceRoot (unitSeries (g (T.pair i)) x))⁻¹ *
    (C (T.scale g o i) * g (T.marked o i) x)

def series (x : X) : Direction :=
  ∑ o ∈ T.atoms, g (T.joint o) x * ∏ i ∈ T.legs, T.leg g o i x

theorem graded_leg (hg : ∀ f, Graded (g f)) (o : T.Ω) (i : T.I) :
    Graded (T.leg g o i) :=
  ((unit_graded (hg _)).mul ((unit_graded (hg _)).root
    (unit_zero (hg _)))).inv.mul ((Graded.constant _).mul (hg _))

theorem graded (hg : ∀ f, Graded (g f)) : Graded (T.series g) :=
  Graded.sum fun o _ => (hg _).mul (Graded.prod fun i _ => T.graded_leg g hg o i)

theorem ordinary_eq (hg : ∀ f, Graded (g f)) (hq : T.Positive (base ∘ g)) (hu : T.Positive u) :
    (T.ordinary g u hg hq hu).series = T.series g := by
  funext x
  refine sum_congr rfl fun o ho => ?_
  have h : base (g (T.joint o)) ≠ 0 := (hq.joint o ho).ne'
  change C (base (g (T.joint o))) * (unitSeries (g (T.joint o)) x *
    ∏ i ∈ T.legs, T.leg g o i x) = _
  rw [unitSeries,ite_eq_right h,← mul_assoc,← mul_assoc,← map_mul,mul_inv_cancel₀ h,map_one,one_mul]

end Panel

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Profile
end
