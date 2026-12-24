module

public import ONModel3D.StatisticalMechanics.Stiffness.Orbit.Exponent

/-! The slope of the first variation of the half energy in a second direction. Its
conditional mean given the plane has a slope which converges in probability to a
constant, continuity/orbit-score.md, (10). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Orbit

open Filter MeasureTheory
open PhaseDiagram (LatticeBond)
open PhaseDiagram.Infrared (Generator difference)
open Joint (angle HasSystems HasSpinPair)
open Markov (level)
open CenterPlane (observed observed_le)
open QuantumFieldTheory.SpinField.OrderedPhase (Scale)
open QuantumFieldTheory.SpinField.Critical (RealTest)
open scoped Topology

variable {N : ℕ+} {β κ c m a : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {T : SpinSpace N →L[ℝ] SpinSpace N} {y : SpinSpace N} {b g : RealTest}

theorem angle_add (r : Scale) (hb : HasCompactSupport (⇑b)) (hg : HasCompactSupport (⇑g))
    (hs : HasCompactSupport (⇑(b + g))) : angle r (b + g) hs = angle r b hb + angle r g hg := by
  ext x
  rw [Finsupp.add_apply, Joint.angle_apply, Joint.angle_apply, Joint.angle_apply]
  exact mul_add _ _ _

theorem difference_add (a a' : Site →₀ ℝ) (e : LatticeBond) :
    difference (a + a') e = difference a e + difference a' e := by
  simp only [difference, Finsupp.add_apply]
  ring

theorem first_add (B : Generator N) (P : Finset LatticeBond) (a a' : Site →₀ ℝ)
    (σ : SpinConfiguration N) : first β B P (a + a') σ = first β B P a σ + first β B P a' σ := by
  simp only [first, bondTotal, next, difference_add, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun e _ => by ring

theorem second_add (B : Generator N) (P : Finset LatticeBond) (a a' : Site →₀ ℝ)
    (σ : SpinConfiguration N) : second β B P (a + a') (a + a') σ =
      second β B P a a σ + 2 * second β B P a' a σ + second β B P a' a' σ := by
  simp only [second, bondTotal, next, difference_add, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun e _ => by ring

/-- The conditional dispersion along one direction converges. -/
theorem inProb_self (hβ : 0 < β) (hν : IsPhase β ν) (hT : T.adjoint = -T)
    (hS : HasSystems β ν T y κ c m) (ha : HasSpinPair ν y a) (hb : HasCompactSupport (⇑b))
    {P : Scale → Finset LatticeBond} (hP : ∀ r, Covers (P r) r b hb) :
    ∃ d, InProb ν.toMeasure atTop (fun r => dispersion (observed N (level 0 0)) ν.toMeasure
      (first β (Ward.generator T hT) (P r) (angle r b hb))
      (second β (Ward.generator T hT) (P r) (angle r b hb) (angle r b hb))) d := by
  obtain ⟨α, hα⟩ := exists_exponent hβ hν hT hS ha hb hP
  obtain ⟨K, hK, hKt⟩ := eventually_tame b
  obtain ⟨C, L, M, h⟩ := exists_isTurn hβ hν hT hK
  exact ⟨_, inProb_dispersion (observed_le N (level 0 0)) ((hKt K le_rfl).mono fun r hr =>
    h r b hb (P r) hr (hP r).incident) hα⟩

/-- The slope of the first variation in a second direction converges. -/
theorem inProb_first (hβ : 0 < β) (hν : IsPhase β ν) (hT : T.adjoint = -T)
    (hS : HasSystems β ν T y κ c m) (ha : HasSpinPair ν y a) (hb : HasCompactSupport (⇑b))
    (hg : HasCompactSupport (⇑g)) (hs : HasCompactSupport (⇑(b + g)))
    {P : Scale → Finset LatticeBond} (hP : ∀ r, Covers (P r) r b hb) (hP' : ∀ r, Covers (P r) r g hg)
    (hPs : ∀ r, Covers (P r) r (b + g) hs) :
    ∃ d, InProb ν.toMeasure atTop (fun r => condSlope (observed N (level 0 0)) ν.toMeasure
      (first β (Ward.generator T hT) (P r) (angle r b hb))
      (first β (Ward.generator T hT) (P r) (angle r g hg))
      (second β (Ward.generator T hT) (P r) (angle r g hg) (angle r b hb))) d := by
  let B := Ward.generator T hT
  obtain ⟨d₁, h1⟩ := inProb_self hβ hν hT hS ha hb hP
  obtain ⟨d₂, h2⟩ := inProb_self hβ hν hT hS ha hg hP'
  obtain ⟨d₃, h3⟩ := inProb_self hβ hν hT hS ha hs hPs
  have hc (k : ℕ) (Q : Finset LatticeBond) (w : LatticeBond → ℝ) := continuous_bondTotal B k Q w
  refine ⟨_, inProb_mixed (observed_le N (level 0 0)) (fun r => hc 1 _ _) (fun r => hc 1 _ _)
    (fun r => hc 2 _ _) (fun r => hc 2 _ _) (fun r => hc 2 _ _) h1 h2 (c := d₃) ?_⟩
  have e1 (r : Scale) : first β B (P r) (angle r (b + g) hs) =
      fun σ => first β B (P r) (angle r b hb) σ + first β B (P r) (angle r g hg) σ :=
    funext fun σ => by rw [angle_add r hb hg hs, first_add]
  have e2 (r : Scale) : second β B (P r) (angle r (b + g) hs) (angle r (b + g) hs) =
      fun σ => second β B (P r) (angle r b hb) (angle r b hb) σ +
        2 * second β B (P r) (angle r g hg) (angle r b hb) σ +
          second β B (P r) (angle r g hg) (angle r g hg) σ :=
    funext fun σ => by rw [angle_add r hb hg hs, second_add]
  change InProb _ _ (fun r => dispersion _ _ (first β B (P r) (angle r (b + g) hs))
    (second β B (P r) (angle r (b + g) hs) (angle r (b + g) hs))) d₃ at h3
  simp only [e1, e2] at h3
  exact h3

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Orbit
end
