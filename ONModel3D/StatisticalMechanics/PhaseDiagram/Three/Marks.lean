module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Quenched.Variational
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Length.Curvature

/-! From the finite squared-field concavity of os/contraction.md, line 160,
to the marked variational expression of continuity/sphere.md, lines 31–36.
The linear term on the marked coordinate is absorbed into its site potential
before averaging the finite-volume pressures. -/

@[expose] public section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Three

open Filter Set Quenched
open scoped Classical

variable {N : ℕ+} {β s : ℝ} {i j : Fin N}

def SquareField (β : ℝ) (i j : Fin N) : Prop :=
  ∀ {T : Type} [Fintype T] [AddCommGroup T] (π : Site →+ T) (W : T → ℝ → ℝ),
    (∀ k, Continuous (W k)) → (∀ k, ConcaveOn ℝ (Icc (-1 : ℝ) 1) (W k)) →
    ∀ s : ℝ, 0 ≤ s → ConcaveOn ℝ (Ioi 0) (fun t =>
      Length.logTilt (torusLaw N β π).toMeasure
        (fun η => ∑ k, ((s * Real.sqrt t) * (η k).val i + W k ((η k).val j))))

variable {T : Type} [Fintype T] [AddCommGroup T] {P : Perturbation N}

theorem SquareField.concaveOn_score (h : SquareField β P.i P.j) (π : Site →+ T)
    (hs : 0 ≤ s) (hP : P.Admissible) (ω : T → Option (Fin 3)) :
    ConcaveOn ℝ (Ioi 0) (fun t => Length.logTilt (torusLaw N β π).toMeasure
      (P.score s (Real.sqrt t) ω)) := by
  let W (k : T) (y : ℝ) := (s * P.δ) * y + potential P.V (ω k) y
  have hc (k : T) : Continuous (W k) :=
    (continuous_id'.const_mul _).add (continuous_potential P.V P.cont (ω k))
  have hq (k : T) : ConcaveOn ℝ (Icc (-1) 1) (W k) :=
    (Length.concaveOn_linear _).add (concaveOn_potential P.V hP (ω k))
  convert h π W hc hq s hs using 1
  funext t
  apply congrArg (Length.logTilt _)
  funext η
  simp only [Perturbation.score, exponent, W, mul_add, mul_assoc, add_assoc]

theorem SquareField.concaveOn_quotient (h : SquareField β P.i P.j) (π : Site →+ T)
    (hs : Valid s P.c) (hP : P.Admissible) :
    ConcaveOn ℝ (Ioi 0) (fun t => P.quotient β π s (Real.sqrt t)) := by
  have hc (ω : T → Option (Fin 3)) : ConcaveOn ℝ (Ioi 0) (fun t => mass s P.c ω *
      Length.logTilt (torusLaw N β π).toMeasure (P.score s (Real.sqrt t) ω)) :=
    (h.concaveOn_score π hs.nonneg hP ω).smul (mass_nonneg hs.nonneg P.coeff hs.total ω)
  have hr : ConcaveOn ℝ (Ioi 0) (fun t => P.pressureChange β π s (Real.sqrt t)) := by
    refine ⟨convex_Ioi _, ?_⟩
    intro x hx y hy a b ha hb hab
    simp only [Perturbation.pressureChange, Finset.smul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun ω _ => (hc ω).2 hx hy ha hb hab
  simp only [Perturbation.quotient, div_eq_inv_mul]
  exact hr.smul (inv_nonneg.mpr (mul_nonneg hs.nonneg (Nat.cast_nonneg _)))

theorem SquareField.hasMarks [Length.CompactMarginals N β] (h : SquareField β i j)
    (hf : Quenched.Formula N β) : Length.HasMarks β i j := by
  intro δ q c V hc hv hk
  let P : Perturbation N := ⟨i,j,δ,c,V,hc,hv⟩
  have hP : P.Admissible := hk
  let f (n : ℕ) (t : ℝ) := P.quotient β (dyadicProjection (outer n)) (rate n) (Real.sqrt t) - q
  refine Length.concaveOn_of_tendsto (F := f) (l := atTop) ?_ ?_
  · filter_upwards [P.eventually_valid_rate] with n hn
    exact (h.concaveOn_quotient (P := P) (dyadicProjection (outer n)) hn hP).sub
      (convexOn_const q (convex_Ioi _))
  · intro t ht
    have he := P.optimum_sub (β := β) (Real.sqrt t) q
    exact he.symm ▸ (hf P hP _ (Real.sqrt_pos.mpr ht)).sub_const q

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Three
end
