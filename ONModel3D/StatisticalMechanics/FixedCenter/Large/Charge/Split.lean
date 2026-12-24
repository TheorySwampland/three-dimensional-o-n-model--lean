module

public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Charge.Frequency
public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Plane.Torus

/-! The part of a table which changes sign under a translation carries at most
the curvature of the table, continuity/smooth-charge.md, lines 141–165. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Charge

open Spectrum

variable {N : ℕ+} {β : ℝ} {i j : Fin N}

section Torus

variable {T : Type} [AddCommGroup T] [Fintype T] {p : Site →+ T}

theorem curvature_parallelogram (f g : T → ℝ) :
    torusCurvature β p i j (timeTable (f + g)) + torusCurvature β p i j (timeTable (f - g)) =
      2 * torusCurvature β p i j (timeTable f) + 2 * torusCurvature β p i j (timeTable g) := by
  simp only [curvature_time, Pi.add_apply, Pi.sub_apply]
  have h1 : ∑ x, (f x + g x)^2 + ∑ x, (f x - g x)^2 = 2 * ∑ x, f x^2 + 2 * ∑ x, g x^2 := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun x _ => by ring
  have h2 : (∑ x, ∑ y, (f x + g x) * (f y + g y) * corr β p i j (y-x)) +
      ∑ x, ∑ y, (f x - g x) * (f y - g y) * corr β p i j (y-x) =
      2 * (∑ x, ∑ y, f x * f y * corr β p i j (y-x)) +
        2 * ∑ x, ∑ y, g x * g y * corr β p i j (y-x) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
  linear_combination β * contactMean β p i j * h1 - β^2 * h2

theorem curvature_shift (f : T → ℝ) (a : T) :
    torusCurvature β p i j (timeTable fun x => f (x + a)) =
      torusCurvature β p i j (timeTable f) := by
  simp only [curvature_time]
  have h1 : ∑ x, f (x + a)^2 = ∑ x, f x^2 := Equiv.sum_comp (Equiv.addRight a) fun x => f x^2
  have h2 : ∑ x, ∑ y, f (x + a) * f (y + a) * corr β p i j (y-x) =
      ∑ x, ∑ y, f x * f y * corr β p i j (y-x) := by
    rw [← Equiv.sum_comp (Equiv.addRight a) fun x => ∑ y, f x * f y * corr β p i j (y-x)]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Equiv.sum_comp (Equiv.addRight a) fun y => f (Equiv.addRight a x) * f y *
      corr β p i j (y - Equiv.addRight a x)]
    refine Finset.sum_congr rfl fun y _ => ?_
    simp only [Equiv.coe_addRight, add_sub_add_right_eq_sub]
  rw [h1, h2]

/-- The part which changes sign under a translation. -/
def oddPart (a : T) (f : T → ℝ) (x : T) : ℝ := (f x - f (x + a)) / 2

theorem curvature_oddPart_le (hβ : 0 ≤ β) (hij : i ≠ j) (f : T → ℝ) (a : T) :
    torusCurvature β p i j (timeTable (oddPart a f)) ≤ torusCurvature β p i j (timeTable f) := by
  let e : T → ℝ := fun x => (f x + f (x + a)) / 2
  have h := curvature_parallelogram (β := β) (p := p) (i := i) (j := j) e (oddPart a f)
  have h1 : e + oddPart a f = f := by
    funext x
    change (f x + f (x + a)) / 2 + (f x - f (x + a)) / 2 = f x
    ring
  have h2 : e - oddPart a f = fun x => f (x + a) := by
    funext x
    change (f x + f (x + a)) / 2 - (f x - f (x + a)) / 2 = f (x + a)
    ring
  rw [h1, h2, curvature_shift] at h
  have h3 := Plane.torusCurvature_nonneg hβ hij p (timeTable e)
  linarith only [h, h3]

omit [Fintype T] in
theorem oddPart_shift {a : T} {f : T → ℝ} (h : ∀ x, f (x + a + a) = f x) (x : T) :
    oddPart a f (x + a) = -oddPart a f x := by
  unfold oddPart
  rw [h]
  ring

end Torus

/-- The table of a section which changes sign in both transverse directions. -/
def oddSection {M : ℕ} (q : ℕ) (g : ZMod M × ZMod M → ℝ) (x : ZMod M × ZMod M) : ℝ :=
  (g x - g (x + ((q : ZMod M), 0)) - g (x + (0, (q : ZMod M))) +
    g (x + ((q : ZMod M), 0) + (0, (q : ZMod M)))) / 4

/-- The curvature of a table which has period `2q` in both directions of the
section is bounded below by the stiffness and its odd part. -/
theorem stiffness_oddSection_le {n M q : ℕ} [NeZero n] [NeZero M] (hβ : 0 ≤ β) (hij : i ≠ j)
    (hq : 2 ≤ q) (hM : 2 * q ∣ M) (g : ZMod M × ZMod M → ℝ)
    (h1 : ∀ x, g (x + ((q : ZMod M), 0) + ((q : ZMod M), 0)) = g x)
    (h2 : ∀ x, g (x + (0, (q : ZMod M)) + (0, (q : ZMod M))) = g x) :
    stiffness β i j n M q * (n * ∑ x, oddSection q g x^2) ≤
      torusCurvature β (prismMap n M) i j (timeTable fun x : Prism n M => g x.2) := by
  let a : Prism n M := (0, ((q : ZMod M), 0))
  let b : Prism n M := (0, (0, (q : ZMod M)))
  let f : Prism n M → ℝ := fun x => g x.2
  have he : (fun x : Prism n M => oddSection q g x.2) = oddPart b (oddPart a f) := by
    funext x
    change oddSection q g x.2 = ((g x.2 - g (x.2 + ((q : ZMod M), 0))) / 2 -
      (g (x.2 + (0, (q : ZMod M))) - g (x.2 + (0, (q : ZMod M)) + ((q : ZMod M), 0))) / 2) / 2
    rw [add_right_comm x.2 (0, (q : ZMod M))]
    unfold oddSection
    ring
  have h3 (x : ZMod M × ZMod M) : oddSection q g (x + ((q : ZMod M), 0)) = -oddSection q g x := by
    unfold oddSection
    rw [h1, add_right_comm x ((q : ZMod M), 0) ((0 : ZMod M), (q : ZMod M)),
      add_right_comm (x + ((q : ZMod M), 0)) ((q : ZMod M), 0) ((0 : ZMod M), (q : ZMod M)),
      add_right_comm x ((q : ZMod M), 0) ((0 : ZMod M), (q : ZMod M)), h1]
    ring
  have h4 (x : ZMod M × ZMod M) : oddSection q g (x + (0, (q : ZMod M))) = -oddSection q g x := by
    unfold oddSection
    rw [h2, add_right_comm x ((0 : ZMod M), (q : ZMod M)) ((q : ZMod M), 0), h2]
    ring
  refine (antiperiodic_curvature hβ hq hM _ h3 h4).trans ?_
  rw [he]
  exact (curvature_oddPart_le hβ hij _ b).trans (curvature_oddPart_le hβ hij f a)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Charge
end
