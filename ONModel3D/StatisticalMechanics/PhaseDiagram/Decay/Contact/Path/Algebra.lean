module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Contact.Path.Link
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring

/-! The exact first and second moments of the centered times on one bridge in a
field, in terms of the masses of prescribed chains, plateau/tilted.md (1). Only the
cuts and the equation of the weight at one site are used. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Contact.Path

open QuantumFieldTheory.SpinField.NonGaussian

variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I] {g : Bridge.Graph I E}

/-- The equation of a weight in the field of the window `f`: the squared radius at `x` is
the sum of the closed chains at `x` and of the chains to the field. -/
def IsWeight (g : Bridge.Graph I E) (κ s : ℂ) (f : I → ℝ) (F : Table I) : Prop :=
  ∀ x, time x F = F - κ • (link g (pt x) (pt x)).val F -
    s • (link g (pt x) f * link g (pt x) f).val F

variable {κ s : ℂ} {f : I → ℝ} {F : Table I} {x y : I} {P P' : chains g}

theorem IsWeight.relation (h : IsWeight g κ s f F) (hP : IsCut g x P P') :
    mass F P = κ * mass F (P * link g (pt x) (pt x)) +
      s * mass F (P * (link g (pt x) f * link g (pt x) f)) + mass F P' := by
  rw [← mass_time hP F]
  change _ = _ + _ + (P.val (time x F)).val 1
  rw [h x, map_sub, map_sub, map_smul, map_smul]
  change (P.val F).val 1 = κ * (P.val ((link g (pt x) (pt x)).val F)).val 1 +
    s * (P.val ((link g (pt x) f * link g (pt x) f).val F)).val 1 +
    ((P.val F).val 1 - κ * (P.val ((link g (pt x) (pt x)).val F)).val 1 -
      s * (P.val ((link g (pt x) f * link g (pt x) f).val F)).val 1)
  ring

section Cuts

variable (g f x y)

theorem cut_window : IsCut g x (link g f f) (link g (pt x) f ^ 2) :=
  (isCut_link x f f).congr rfl (by rw [link_symm g f]; ring)

theorem cut_leg : IsCut g x (link g (pt y) f) (link g (pt x) (pt y) * link g (pt x) f) :=
  (isCut_link x (pt y) f).congr rfl (by rw [link_symm g (pt y)])

theorem cut_across : IsCut g x (link g (pt x) (pt y))
    (link g (pt x) (pt x) * link g (pt x) (pt y)) := isCut_link x _ _

theorem cut_across' : IsCut g y (link g (pt x) (pt y))
    (link g (pt x) (pt y) * link g (pt y) (pt y)) := isCut_link y _ _

theorem cut_loop : IsCut g x (link g (pt y) (pt y)) (link g (pt x) (pt y) ^ 2) :=
  (isCut_link x _ _).congr rfl (by rw [link_symm g (pt y)]; ring)

end Cuts

/-- The first moment of the centered time, contact.md (3). -/
theorem IsWeight.first (h : IsWeight g κ s f F) (x : I) :
    mass (time x F) (link g f f) - (κ + 2) / 2 * mass (time x (time x F)) (link g f f) =
      s * mass F (link g (pt x) f ^ 4) := by
  have c1 := cut_window g f x
  have ca := cut_leg g f x x
  have c2 : IsCut g x (link g (pt x) f ^ 2)
      ((2 : ℂ) • (link g (pt x) f ^ 2 * link g (pt x) (pt x))) :=
    (ca.mul ca).congr (by ring) (by rw [Algebra.smul_def, map_ofNat]; ring)
  have h1 := h.relation c2
  rw [mass_time c1, mass_time c1, mass_time c2, map_smul, smul_eq_mul]
  rw [map_smul, smul_eq_mul, show link g (pt x) f ^ 2 * (link g (pt x) f * link g (pt x) f) =
    link g (pt x) f ^ 4 by ring] at h1
  linear_combination h1

/-- The mass with `r` chains from each of the two sites to the window and `4 - r` chains
between the sites. -/
def cross (g : Bridge.Graph I E) (f : I → ℝ) (F : Table I) (x y : I) (r : ℕ) : ℂ :=
  mass F (link g (pt x) (pt y) ^ (4 - r) * link g (pt x) f ^ r * link g (pt y) f ^ r)

/-- The second moment of the centered times at two sites. -/
theorem IsWeight.second (h : IsWeight g κ s f F) (x y : I) :
    mass (time x (time y F)) (link g f f) -
        (κ + 2) / 2 * mass (time x (time y (time y F))) (link g f f) -
        (κ + 2) / 2 * mass (time x (time x (time y F))) (link g f f) +
        (κ + 2) ^ 2 / 4 * mass (time x (time x (time y (time y F)))) (link g f f) =
      2 * κ * (κ + 1) * cross g f F x y 1 + 2 * (2 - κ) * s * cross g f F x y 2 +
        2 * s ^ 2 * cross g f F x y 3 := by
  have o := cut_window g f x
  have ax := cut_leg g f x x
  have ay := cut_leg g f y x
  have bx := cut_leg g f x y
  have by' := cut_leg g f y y
  have dx := cut_across g x y
  have dy := cut_across' g x y
  have px := cut_across g x x
  have py := cut_loop g y x
  have rx := cut_loop g x y
  have ry := cut_across g y y
  rw [link_symm g (pt y) (pt x)] at ay py
  have relx {P P' Q₁ Q₂ : chains g} (hP : IsCut g x P P') (e₁ : P * link g (pt x) (pt x) = Q₁)
      (e₂ : P * (link g (pt x) f * link g (pt x) f) = Q₂) :
      mass F P = κ * mass F Q₁ + s * mass F Q₂ + mass F P' := by
    subst e₁ e₂
    exact h.relation hP
  have rely {P P' Q₁ Q₂ : chains g} (hP : IsCut g y P P') (e₁ : P * link g (pt y) (pt y) = Q₁)
      (e₂ : P * (link g (pt y) f * link g (pt y) f) = Q₂) :
      mass F P = κ * mass F Q₁ + s * mass F Q₂ + mass F P' := by
    subst e₁ e₂
    exact h.relation hP
  simp only [cross]
  clear h
  generalize link g (pt x) f = a at *
  generalize link g (pt y) f = b at *
  generalize link g (pt x) (pt y) = d at *
  generalize link g (pt x) (pt x) = p at *
  generalize link g (pt y) (pt y) = r at *
  have two (P : chains g) : (2 : ℂ) • P = 2 * P := by rw [Algebra.smul_def, map_ofNat]
  have c1 : IsCut g y (a ^ 2) ((2 : ℂ) • (a * b * d)) :=
    (ay.mul ay).congr (by ring) (by rw [two]; ring)
  have c2 : IsCut g y (a * b * d) (b ^ 2 * d ^ 2 + (2 : ℂ) • (a * b * d * r)) :=
    ((ay.mul by').mul dy).congr rfl (by rw [two]; ring)
  have c3 : IsCut g x (a ^ 2) ((2 : ℂ) • (a ^ 2 * p)) :=
    (ax.mul ax).congr (by ring) (by rw [two]; ring)
  have c4 : IsCut g y (a ^ 2 * p) ((2 : ℂ) • (a * b * d * p) + a ^ 2 * d ^ 2) :=
    (c1.mul py).congr rfl (by rw [two, two]; ring)
  have c5 : IsCut g y (a * b * d * p)
      (b ^ 2 * d ^ 2 * p + (2 : ℂ) • (a * b * d * p * r) + d ^ 3 * a * b) :=
    (c2.mul py).congr rfl (by rw [two, two]; ring)
  have c6 : IsCut g y (a ^ 2 * d ^ 2) ((2 : ℂ) • (d ^ 3 * a * b) + (2 : ℂ) • (a ^ 2 * d ^ 2 * r)) :=
    (c1.mul (dy.mul dy)).congr (by ring) (by simp only [two]; ring)
  have c7 : IsCut g x (a * b * d) ((2 : ℂ) • (a * b * d * p) + a ^ 2 * d ^ 2) :=
    ((ax.mul bx).mul dx).congr rfl (by rw [two]; ring)
  have c8 : IsCut g x (a * b * d * r)
      ((2 : ℂ) • (a * b * d * p * r) + a ^ 2 * d ^ 2 * r + d ^ 3 * a * b) :=
    (c7.mul rx).congr rfl (by simp only [two]; ring)
  have c9 : IsCut g x (b ^ 2 * d ^ 2) ((2 : ℂ) • (d ^ 3 * a * b) + (2 : ℂ) • (b ^ 2 * d ^ 2 * p)) :=
    ((bx.mul bx).mul (dx.mul dx)).congr (by ring) (by simp only [two]; ring)
  have c10 : IsCut g y (a ^ 3 * b * d)
      ((3 : ℂ) • (d ^ 2 * a ^ 2 * b ^ 2) + (2 : ℂ) • (a ^ 3 * b * d * r)) :=
    ((c1.mul ay).mul (by'.mul dy)).congr (by ring) (by
      rw [two, two, show (3 : ℂ) • (d ^ 2 * a ^ 2 * b ^ 2) = 3 * (d ^ 2 * a ^ 2 * b ^ 2) by
        rw [Algebra.smul_def, map_ofNat]]
      ring)
  have c11 : IsCut g x (a * b ^ 3 * d)
      ((3 : ℂ) • (d ^ 2 * a ^ 2 * b ^ 2) + (2 : ℂ) • (a * b ^ 3 * d * p)) :=
    ((ax.mul (bx.mul (bx.mul bx))).mul dx).congr (by ring) (by
      rw [two, show (3 : ℂ) • (d ^ 2 * a ^ 2 * b ^ 2) = 3 * (d ^ 2 * a ^ 2 * b ^ 2) by
        rw [Algebra.smul_def, map_ofNat]]
      ring)
  have r1 := relx c7 (Q₁ := a * b * d * p) (Q₂ := a ^ 3 * b * d) rfl (by ring)
  have r2 := rely c2 (Q₁ := a * b * d * r) (Q₂ := a * b ^ 3 * d) rfl (by ring)
  have r3 := rely c5 (Q₁ := a * b * d * p * r) (Q₂ := a * b ^ 3 * d * p) rfl (by ring)
  have r4 := relx c8 (Q₁ := a * b * d * p * r) (Q₂ := a ^ 3 * b * d * r) (by ring) (by ring)
  have r5 := rely c6 (Q₁ := a ^ 2 * d ^ 2 * r) (Q₂ := d ^ 2 * a ^ 2 * b ^ 2) rfl (by ring)
  have r6 := relx c9 (Q₁ := b ^ 2 * d ^ 2 * p) (Q₂ := d ^ 2 * a ^ 2 * b ^ 2) rfl (by ring)
  have r7 := rely c10 (Q₁ := a ^ 3 * b * d * r) (Q₂ := d * a ^ 3 * b ^ 3) rfl (by ring)
  have r8 := relx c11 (Q₁ := a * b ^ 3 * d * p) (Q₂ := d * a ^ 3 * b ^ 3) rfl (by ring)
  have t2 : mass (time y F) (a * b * d) = mass F (b ^ 2 * d ^ 2) + 2 * mass F (a * b * d * r) := by
    rw [mass_time c2, map_add, map_smul, smul_eq_mul]
  have t4 : mass (time y F) (a ^ 2 * p) = 2 * mass F (a * b * d * p) + mass F (a ^ 2 * d ^ 2) := by
    rw [mass_time c4, map_add, map_smul, smul_eq_mul]
  rw [mass_time o, mass_time c1, mass_time o, mass_time c1, map_smul, map_smul, t2, mass_time o,
    mass_time c3, map_smul, t4, mass_time o, mass_time c3, map_smul, mass_time c4, map_add,
    map_smul, mass_time c5, mass_time c6]
  simp only [map_add, map_smul, smul_eq_mul, show 4 - 1 = 3 from rfl, show 4 - 2 = 2 from rfl,
    show 4 - 3 = 1 from rfl, pow_one] at *
  linear_combination r1 + r2 - (κ + 2) * r3 - (κ + 2) * r4 - (κ + 1) * r5 - (κ + 1) * r6 +
    s * r7 + s * r8

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Contact.Path
end
