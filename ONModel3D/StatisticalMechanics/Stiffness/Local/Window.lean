module

public import ONModel3D.StatisticalMechanics.Stiffness.Local.Place
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.Linarith

/-! The density of the angles of a window relative to a given environment, as a
mean of the change of the Boltzmann weight over the signs,
continuity/scalar-variance/field.md, the display before (5). Changing the
reference environment divides the density by a constant. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Local

open Filter MeasureTheory
open Mark (Axes)
open Color (amplitude cover covered paint)
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram (LatticeBond)
open ConstructiveQFT.Model.Ising3D.ScalingLimit.FiniteSpin (sign)
open scoped Classical InnerProductSpace Topology

variable {N : ℕ+} {β s : ℝ} {E : Axes N} {A B Λ : Finset Site} {v : Option (Finset Site)}
  {η : SpinConfiguration N} {t r : ↥A → ℝ} {f : Tables → ℝ} {a a' : Site → ℝ}

theorem bond_congr (ha : ∀ x ∉ A, a' x = a x) {d : LatticeBond} (hd : d ∉ incidentBonds A) :
    Frozen.bond β a' d = Frozen.bond β a d := by
  rw [mem_incident, not_or] at hd
  rw [Frozen.bond, Frozen.bond, ha _ hd.1, ha _ hd.2]

/-- Changing the amplitudes in a window changes a larger energy as the energy
of the window. -/
theorem energy_window (hA : A ⊆ Λ) (ha : ∀ x ∉ A, a' x = a x) (ω : Site → Bool) :
    Frozen.energy Λ (Frozen.bond β a') (Frozen.site s a') ω =
      Frozen.energy Λ (Frozen.bond β a) (Frozen.site s a) ω +
        (Frozen.energy A (Frozen.bond β a') (Frozen.site s a') ω -
          Frozen.energy A (Frozen.bond β a) (Frozen.site s a) ω) := by
  have hs := incident_mono hA
  have h1 : ∑ d ∈ incidentBonds Λ \ incidentBonds A,
      Frozen.bond β a' d * (sign (ω d.1) * sign (ω (target d))) =
        ∑ d ∈ incidentBonds Λ \ incidentBonds A,
          Frozen.bond β a d * (sign (ω d.1) * sign (ω (target d))) :=
    Finset.sum_congr rfl fun d hd => by rw [bond_congr ha (Finset.mem_sdiff.mp hd).2]
  have h2 : ∑ x ∈ Λ \ A, Frozen.site s a' x * sign (ω x) =
      ∑ x ∈ Λ \ A, Frozen.site s a x * sign (ω x) :=
    Finset.sum_congr rfl fun x hx => by
      rw [Frozen.site, Frozen.site, ha x (Finset.mem_sdiff.mp hx).2]
  simp only [Frozen.energy, ← Finset.sum_sdiff hs, ← Finset.sum_sdiff hA, h1, h2]
  ring

theorem continuous_energy (A : Finset Site) (J : LatticeBond → ℝ) (g : Site → ℝ) :
    Continuous (Frozen.energy A J g) :=
  (continuous_finsetSum _ fun _ _ => continuous_const.mul
    ((Frozen.continuous_sign _).mul (Frozen.continuous_sign _))).add
    (continuous_finsetSum _ fun x _ => continuous_const.mul (Frozen.continuous_sign x))

/-- Changing the amplitudes in a window tilts the law of one colour. -/
theorem integral_modify (hβ : 0 ≤ β) (ha : ∀ x, 0 ≤ a x) (ha' : ∀ x, 0 ≤ a' x)
    (hv : ∀ Λ ∈ v, A ⊆ Λ) (h : ∀ x ∉ A, a' x = a x) {F : (Site → Bool) → ℝ}
    (hF : Continuous F) :
    let Δ (ω : Site → Bool) := Frozen.energy A (Frozen.bond β a') (Frozen.site s a') ω -
      Frozen.energy A (Frozen.bond β a) (Frozen.site s a) ω
    ∫ ω, F ω ∂(single β s v a').toMeasure =
      (∫ ω, F ω * Real.exp (Δ ω) ∂(single β s v a).toMeasure) /
        ∫ ω, Real.exp (Δ ω) ∂(single β s v a).toMeasure := by
  intro Δ
  have cΔ : Continuous fun ω => Real.exp (Δ ω) :=
    ((continuous_energy _ _ _).sub (continuous_energy _ _ _)).rexp
  have cF : Continuous fun ω => F ω * Real.exp (Δ ω) := hF.mul cΔ
  have hbox (Λ : Finset Site) (hΛ : A ⊆ Λ) :
      ∫ ω, F ω ∂(single β s (some Λ) a').toMeasure =
      (∫ ω, F ω * Real.exp (Δ ω) ∂(single β s (some Λ) a).toMeasure) /
        ∫ ω, Real.exp (Δ ω) ∂(single β s (some Λ) a).toMeasure := by
    rw [integral_some _ _ _ _ hF, integral_some _ _ _ _ cF, integral_some _ _ _ _ cΔ]
    simp only [Frozen.plus, Frozen.sample_eq, Frozen.partition, energy_window hΛ h, Real.exp_add]
    have hz : ∑ b : ↥Λ → Bool, Real.exp (Frozen.energy Λ (Frozen.bond β a) (Frozen.site s a)
        (Frozen.merge (fun _ => true) b)) ≠ 0 :=
      (Frozen.partition_pos Λ (Frozen.bond β a) (Frozen.site s a) fun _ => true).ne'
    rw [div_div_div_cancel_right₀ hz]
    congr 1 <;> exact Finset.sum_congr rfl fun b _ => by simp only [Δ]; ring
  match v with
  | some Λ => exact hbox Λ (hv Λ rfl)
  | none =>
    have hpos : 0 < ∫ ω, Real.exp (Δ ω) ∂(single β s none a).toMeasure :=
      integral_exp_pos (Frozen.integral_test _ cΔ)
    refine tendsto_nhds_unique (tendsto_single hβ ha' s hF)
      (((tendsto_single hβ ha s cF).div (tendsto_single hβ ha s cΔ) hpos.ne').congr' ?_)
    filter_upwards [eventually_ge_atTop A] with Λ hΛ
    exact (hbox Λ hΛ).symm

/-- Tilting both colours tilts the pair. -/
theorem prod_tilt {P Q P' Q' : ProbabilityMeasure (Site → Bool)} {X Y : (Site → Bool) → ℝ}
    (hX : DependsOn X (B : Set Site)) (hY : DependsOn Y (B : Set Site))
    (hP : ∀ F : (Site → Bool) → ℝ, Continuous F →
      ∫ ω, F ω ∂P'.toMeasure = (∫ ω, F ω * X ω ∂P.toMeasure) / ∫ ω, X ω ∂P.toMeasure)
    (hQ : ∀ F : (Site → Bool) → ℝ, Continuous F →
      ∫ ω, F ω ∂Q'.toMeasure = (∫ ω, F ω * Y ω ∂Q.toMeasure) / ∫ ω, Y ω ∂Q.toMeasure)
    (hf : Reads B f) : ∫ p, f p ∂P'.toMeasure.prod Q'.toMeasure =
      (∫ p, f p * (X p.1 * Y p.2) ∂P.toMeasure.prod Q.toMeasure) /
        ∫ p, X p.1 * Y p.2 ∂P.toMeasure.prod Q.toMeasure := by
  have hfY : Reads B fun p => f p * Y p.2 := hf.map₂
    (g := fun p => Y p.2) (fun p q h => hY fun x hx => (h x hx).2) (· * ·)
  have hall : Reads B fun p => f p * (X p.1 * Y p.2) := hf.map₂ (g := fun p => X p.1 * Y p.2)
    (fun p q h => congrArg₂ (· * ·) (hX fun x hx => (h x hx).1) (hY fun x hx => (h x hx).2)) (· * ·)
  have cin : Continuous fun ω => (∫ ζ, f (ω, ζ) * Y ζ ∂Q.toMeasure) / ∫ ζ, Y ζ ∂Q.toMeasure :=
    (continuous_local (hfY.left_integral Q)).div_const _
  rw [integral_prod _ (hf.integrable _), integral_prod _ (hall.integrable _),
    integral_prod_mul X Y]
  simp only [fun ω => hQ (fun ζ => f (ω, ζ)) (continuous_local (hf.right ω))]
  rw [hP _ cin]
  have h1 (ω : Site → Bool) : ∫ ζ, f (ω, ζ) * (X ω * Y ζ) ∂Q.toMeasure =
      (∫ ζ, f (ω, ζ) * Y ζ ∂Q.toMeasure) * X ω := by
    rw [← integral_mul_const]
    exact integral_congr_ae (ae_of_all _ fun ζ => by ring)
  simp only [h1, div_mul_eq_mul_div]
  rw [integral_div, div_div, mul_comm (∫ ζ, Y ζ ∂Q.toMeasure)]

/-- The change of the window energy when the angles become `t`. -/
def shift (β s : ℝ) (E : Axes N) (t : ↥A → ℝ) (η : SpinConfiguration N) (p : Tables) : ℝ :=
  windowEnergy β s E A (place E t η) p - windowEnergy β s E A η p

/-- The density of the angles of a window relative to the environment `η`. -/
def angleDensity (β s : ℝ) (E : Axes N) (v : Option (Finset Site)) (η : SpinConfiguration N)
    (t : ↥A → ℝ) : ℝ := ∫ p, Real.exp (shift β s E t η p) ∂pairLaw β s E v η

theorem dependsOn_energy (A : Finset Site) (J : LatticeBond → ℝ) (g : Site → ℝ) :
    DependsOn (Frozen.energy A J g) (neighborhood A : Set Site) := by
  intro ω ζ h
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun d hd => ?_)
    (Finset.sum_congr rfl fun x hx => ?_)
  · rw [h _ (endpoints_mem hd).1, h _ (endpoints_mem hd).2]
  · rw [h _ (subset_neighborhood A hx)]

theorem reads_windowEnergy (β s : ℝ) (E : Axes N) (A : Finset Site) (η : SpinConfiguration N) :
    Reads (neighborhood A) (windowEnergy β s E A η) := fun _ _ h =>
  congrArg₂ (· + ·) (dependsOn_energy _ _ _ fun x hx => (h x hx).1)
    (dependsOn_energy _ _ _ fun x hx => (h x hx).2)

theorem reads_shift (β s : ℝ) (E : Axes N) (t : ↥A → ℝ) (η : SpinConfiguration N) :
    Reads (neighborhood A) (shift β s E t η) :=
  (reads_windowEnergy β s E A _).map₂ (reads_windowEnergy β s E A _) (· - ·)

theorem angleDensity_pos (β s : ℝ) (E : Axes N) (v : Option (Finset Site))
    (η : SpinConfiguration N) (t : ↥A → ℝ) : 0 < angleDensity β s E v η t :=
  integral_exp_pos (((reads_shift β s E t η).comp Real.exp).integrable _)

/-- Expectations after the angles of a window are changed. -/
theorem integral_place (hβ : 0 ≤ β) (hv : ∀ Λ ∈ v, A ⊆ Λ) (hf : Reads B f) :
    ∫ p, f p ∂pairLaw β s E v (place E t η) =
      (∫ p, f p * Real.exp (shift β s E t η p) ∂pairLaw β s E v η) /
        angleDensity β s E v η t := by
  let X (u : SpinSpace N) (ω : Site → Bool) := Real.exp (Frozen.energy A
      (Frozen.bond β (amplitude u (place E t η))) (Frozen.site s (amplitude u (place E t η))) ω -
    Frozen.energy A (Frozen.bond β (amplitude u η)) (Frozen.site s (amplitude u η)) ω)
  have hX (u : SpinSpace N) : DependsOn (X u) ((B ∪ neighborhood A : Finset Site) : Set Site) := by
    intro ω ζ h
    have h' : ∀ x ∈ (neighborhood A : Set Site), ω x = ζ x := fun x hx =>
      h x (Finset.mem_coe.mpr (Finset.mem_union_right _ (Finset.mem_coe.mp hx)))
    simp only [X, dependsOn_energy A _ _ h']
  have hP (u : SpinSpace N) (F : (Site → Bool) → ℝ) (hF : Continuous F) :=
    integral_modify (s := s) (v := v) hβ (amplitude_nonneg u η)
      (amplitude_nonneg u (place E t η)) hv (fun x hx => amplitude_place_out u hx) hF
  have h := prod_tilt (hX E.p) (hX E.q) (hP E.p) (hP E.q)
    (hf.mono (Finset.subset_union_left (s₂ := neighborhood A)))
  have he (p : Tables) : X E.p p.1 * X E.q p.2 = Real.exp (shift β s E t η p) := by
    simp only [X, ← Real.exp_add, shift, windowEnergy]
    congr 1
    ring
  simp only [he] at h
  exact h

/-- The density relative to another choice of the angles. -/
theorem angleDensity_place (hβ : 0 ≤ β) (hv : ∀ Λ ∈ v, A ⊆ Λ) (t r : ↥A → ℝ) :
    angleDensity β s E v (place E t η) r =
      angleDensity β s E v η r / angleDensity β s E v η t := by
  rw [angleDensity, integral_place hβ hv ((reads_shift β s E r _).comp Real.exp), angleDensity]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun p => ?_)
  dsimp only
  rw [← Real.exp_add, shift, shift, shift, place_place, sub_add_sub_cancel]

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Local
end
