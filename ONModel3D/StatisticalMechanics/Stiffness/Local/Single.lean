module

public import ONModel3D.StatisticalMechanics.Stiffness.Local.Layer
public import ONModel3D.StatisticalMechanics.Stiffness.Frozen.Environment
public import ONModel3D.StatisticalMechanics.Directional.Neighbor
import Mathlib.Tactic.Linarith

/-! The law of the signs of one colour at frozen amplitudes, in a finite region or
in infinite volume, with positive exterior signs. Changing the amplitude at one
site multiplies the law by an exponential of a function of finitely many signs.
The function is linear in the new amplitude, since the amplitude of a site does
not interact with itself. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Local

open Filter MeasureTheory
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram
open QFTModel.ONModel3D.StatisticalMechanics.Directional (adjacent)
open ConstructiveQFT.Model.Ising3D.ScalingLimit.FiniteSpin (sign)
open scoped Classical Topology

variable {β s : ℝ} {a : Site → ℝ} {v : Option (Finset Site)} {Λ : Finset Site} {x : Site}
  {F : (Site → Bool) → ℝ}

/-- The law of the signs in a region, or in infinite volume for `none`. -/
def single (β s : ℝ) (v : Option (Finset Site)) (a : Site → ℝ) :
    ProbabilityMeasure (Site → Bool) :=
  match v with
  | none => Frozen.law β s a
  | some Λ => Frozen.regionLaw Λ (Frozen.bond β a) (Frozen.site s a) fun _ => true

/-- The sites whose signs are not fixed. -/
def Free (v : Option (Finset Site)) (x : Site) : Prop := ∀ Λ ∈ v, x ∈ Λ

/-- The derivative of the energy in the amplitude at `x`. -/
def tension (β s : ℝ) (v : Option (Finset Site)) (a : Site → ℝ) (x : Site) (ω : Site → Bool) : ℝ :=
  sign (ω x) * ((if Free v x then s else 0) +
    β * ∑ y ∈ adjacent x, if Free v x ∨ Free v y then a y * sign (ω y) else 0)

theorem integral_some (β s : ℝ) (Λ : Finset Site) (a : Site → ℝ) (hF : Continuous F) :
    ∫ ω, F ω ∂(single β s (some Λ) a).toMeasure =
      Frozen.plus Λ (Frozen.bond β a) (Frozen.site s a) F :=
  Frozen.integral_regionLaw _ _ _ _ hF

theorem tendsto_single (hβ : 0 ≤ β) (ha : ∀ x, 0 ≤ a x) (s : ℝ) (hF : Continuous F) :
    Tendsto (fun Λ => ∫ ω, F ω ∂(single β s (some Λ) a).toMeasure) atTop
      (𝓝 (∫ ω, F ω ∂(single β s none a).toMeasure)) := by
  simp only [integral_some _ _ _ _ hF]
  exact Frozen.tendsto_plus (Frozen.bond_nonneg hβ ha) _ hF

theorem free_none (x : Site) : Free none x := fun _ h => by simp at h

theorem free_some (Λ : Finset Site) (x : Site) : Free (some Λ) x ↔ x ∈ Λ := by
  simp [Free]

theorem continuous_tension (β s : ℝ) (v : Option (Finset Site)) (a : Site → ℝ) (x : Site) :
    Continuous (tension β s v a x) := by
  refine (Frozen.continuous_sign x).mul (continuous_const.add (continuous_const.mul
    (continuous_finsetSum _ fun y _ => ?_)))
  split_ifs
  exacts [continuous_const.mul (Frozen.continuous_sign y), continuous_const]

/-- The bonds of a region at a given site. -/
theorem sum_incident_site (Λ : Finset Site) (x : Site) (φ : Site → ℝ) :
    ∑ e ∈ incidentBonds Λ, ((if e.1 = x then φ (target e) else 0) +
      if target e = x then φ e.1 else 0) =
        ∑ y ∈ adjacent x, if x ∈ Λ ∨ y ∈ Λ then φ y else 0 := by
  have h1 : Function.Injective fun i : Fin 3 => x + (Pi.single i 1 : Site) := fun i j h => by
    by_contra hn
    have := congrFun (add_left_cancel h) i
    simp [hn] at this
  have h2 : Function.Injective fun i : Fin 3 => x - (Pi.single i 1 : Site) := fun i j h => by
    by_contra hn
    have := congrFun (sub_right_injective h) i
    simp [hn] at this
  have hd : Disjoint (Finset.univ.image fun i : Fin 3 => x + (Pi.single i 1 : Site))
      (Finset.univ.image fun i : Fin 3 => x - (Pi.single i 1 : Site)) := by
    refine Finset.disjoint_left.mpr fun y hy hz => ?_
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨j, _, h⟩ := Finset.mem_image.mp hz
    have h' := congrFun h i
    simp only [Pi.sub_apply, Pi.add_apply, Pi.single_eq_same] at h'
    by_cases hij : i = j
    · subst hij
      simp only [Pi.single_eq_same] at h'
      omega
    · simp only [Pi.single_eq_of_ne hij] at h'
      omega
  rw [adjacent, Finset.sum_union hd, Finset.sum_image fun _ _ _ _ h => h1 h,
    Finset.sum_image fun _ _ _ _ h => h2 h, Finset.sum_add_distrib]
  congr 1
  · rw [← Finset.sum_filter, ← Finset.sum_filter]
    refine Finset.sum_nbij' (fun e => e.2) (fun i => (x, i)) ?_ ?_ ?_ ?_ ?_
    · rintro ⟨y, i⟩ he
      obtain ⟨hi, rfl⟩ := Finset.mem_filter.mp he
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, mem_incident.mp hi⟩
    · intro i hi
      exact Finset.mem_filter.mpr ⟨mem_incident.mpr (Finset.mem_filter.mp hi).2, rfl⟩
    · rintro ⟨y, i⟩ he
      rw [(Finset.mem_filter.mp he).2.symm]
    · exact fun _ _ => rfl
    · rintro ⟨y, i⟩ he
      rw [← (Finset.mem_filter.mp he).2]
      rfl
  · rw [← Finset.sum_filter, ← Finset.sum_filter]
    refine Finset.sum_nbij' (fun e => e.2) (fun i => (x - Pi.single i 1, i)) ?_ ?_ ?_ ?_ ?_
    · rintro ⟨y, i⟩ he
      obtain ⟨he, hx⟩ := Finset.mem_filter.mp he
      have hy : x - Pi.single i 1 = y := sub_eq_of_eq_add hx.symm
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rw [hy, ← hx]
      exact (mem_incident.mp he).symm
    · intro i hi
      have hx : target (x - Pi.single i 1, i) = x := sub_add_cancel _ _
      refine Finset.mem_filter.mpr ⟨mem_incident.mpr ?_, hx⟩
      rw [hx]
      exact (Finset.mem_filter.mp hi).2.symm
    · rintro ⟨y, i⟩ he
      have hx := (Finset.mem_filter.mp he).2
      have hy : x - Pi.single i 1 = y := sub_eq_of_eq_add hx.symm
      rw [hy]
    · exact fun _ _ => rfl
    · rintro ⟨y, i⟩ he
      have hx := (Finset.mem_filter.mp he).2
      have hy : x - Pi.single i 1 = y := sub_eq_of_eq_add hx.symm
      rw [hy]

/-- The energy of a region is affine in each amplitude. -/
theorem energy_update (β s : ℝ) (Λ : Finset Site) (a : Site → ℝ) (x : Site) (r : ℝ)
    (ω : Site → Bool) :
    Frozen.energy Λ (Frozen.bond β (Function.update a x r))
      (Frozen.site s (Function.update a x r)) ω =
    Frozen.energy Λ (Frozen.bond β a) (Frozen.site s a) ω +
      (r - a x) * tension β s (some Λ) a x ω := by
  let φ (y : Site) : ℝ := β * (r - a x) * sign (ω x) * (a y * sign (ω y))
  have h1 (e : LatticeBond) : Frozen.bond β (Function.update a x r) e *
      (sign (ω e.1) * sign (ω (target e))) = Frozen.bond β a e *
        (sign (ω e.1) * sign (ω (target e))) +
          ((if e.1 = x then φ (target e) else 0) + if target e = x then φ e.1 else 0) := by
    have hne : e.1 ≠ target e := fun h => by
      have := congrFun h e.2
      simp [target] at this
    unfold Frozen.bond
    by_cases h1 : e.1 = x
    · have h2 : target e ≠ x := fun h => hne (h1.trans h.symm)
      simp only [h1, h2, Function.update_self, Function.update_of_ne h2, ite_true, ite_false, φ]
      ring
    · by_cases h2 : target e = x
      · simp only [h1, h2, Function.update_self, Function.update_of_ne h1, ite_true, ite_false, φ]
        ring
      · simp only [h1, h2, Function.update_of_ne h1, Function.update_of_ne h2, ite_false]
        ring
  have h2 : ∑ y ∈ Λ, Frozen.site s (Function.update a x r) y * sign (ω y) =
      ∑ y ∈ Λ, Frozen.site s a y * sign (ω y) +
        (r - a x) * (sign (ω x) * if x ∈ Λ then s else 0) := by
    have h3 (y : Site) : Frozen.site s (Function.update a x r) y * sign (ω y) =
        Frozen.site s a y * sign (ω y) + if y = x then (r - a x) * (sign (ω x) * s) else 0 := by
      unfold Frozen.site
      by_cases h : y = x
      · subst h
        simp only [Function.update_self, ite_true]
        ring
      · simp [h]
    simp only [h3, Finset.sum_add_distrib, Finset.sum_ite_eq']
    split_ifs <;> simp
  simp only [Frozen.energy, h1, h2, Finset.sum_add_distrib (f := fun e : LatticeBond =>
    Frozen.bond β a e * (sign (ω e.1) * sign (ω (target e))))]
  rw [sum_incident_site]
  have h4 : ∑ y ∈ adjacent x, (if x ∈ Λ ∨ y ∈ Λ then φ y else 0) =
      (r - a x) * (sign (ω x) * (β * ∑ y ∈ adjacent x,
        if x ∈ Λ ∨ y ∈ Λ then a y * sign (ω y) else 0)) := by
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    split_ifs
    · simp only [φ]
      ring
    · simp
  rw [h4]
  simp only [tension, free_some]
  ring

theorem update_nonneg (ha : ∀ x, 0 ≤ a x) (x : Site) {r : ℝ} (hr : 0 ≤ r) (y : Site) :
    0 ≤ Function.update a x r y := by
  by_cases h : y = x
  · subst h; simpa using hr
  · simpa [h] using ha y

/-- Changing one amplitude tilts the law. -/
theorem integral_update (hβ : 0 ≤ β) (ha : ∀ x, 0 ≤ a x) (v : Option (Finset Site)) (x : Site)
    {r : ℝ} (hr : 0 ≤ r) (hF : Continuous F) :
    ∫ ω, F ω ∂(single β s v (Function.update a x r)).toMeasure =
      (∫ ω, F ω * Real.exp ((r - a x) * tension β s v a x ω) ∂(single β s v a).toMeasure) /
        ∫ ω, Real.exp ((r - a x) * tension β s v a x ω) ∂(single β s v a).toMeasure := by
  have hc (v : Option (Finset Site)) :
      Continuous fun ω => Real.exp ((r - a x) * tension β s v a x ω) :=
    (continuous_const.mul (continuous_tension β s v a x)).rexp
  have hd (v : Option (Finset Site)) :
      Continuous fun ω => F ω * Real.exp ((r - a x) * tension β s v a x ω) := hF.mul (hc v)
  have hbox (Λ : Finset Site) :
      ∫ ω, F ω ∂(single β s (some Λ) (Function.update a x r)).toMeasure =
      (∫ ω, F ω * Real.exp ((r - a x) * tension β s (some Λ) a x ω)
        ∂(single β s (some Λ) a).toMeasure) /
        ∫ ω, Real.exp ((r - a x) * tension β s (some Λ) a x ω)
          ∂(single β s (some Λ) a).toMeasure := by
    rw [integral_some _ _ _ _ hF, integral_some _ _ _ _ (hd _),
      integral_some _ _ _ _ (hc _)]
    simp only [Frozen.plus, Frozen.sample_eq, Frozen.partition, energy_update, Real.exp_add]
    have hz : ∑ b : ↥Λ → Bool, Real.exp (Frozen.energy Λ (Frozen.bond β a) (Frozen.site s a)
        (Frozen.merge (fun _ => true) b)) ≠ 0 :=
      (Frozen.partition_pos Λ (Frozen.bond β a) (Frozen.site s a) fun _ => true).ne'
    rw [div_div_div_cancel_right₀ hz]
    congr 1 <;> exact Finset.sum_congr rfl fun b _ => by ring
  match v with
  | some Λ => exact hbox Λ
  | none =>
    have hpos : 0 < ∫ ω, Real.exp ((r - a x) * tension β s none a x ω)
        ∂(single β s none a).toMeasure :=
      integral_exp_pos (Frozen.integral_test _ (hc none))
    refine tendsto_nhds_unique (tendsto_single hβ (update_nonneg ha x hr) s hF)
      (((tendsto_single hβ ha s (hd none)).div (tendsto_single hβ ha s (hc none))
        hpos.ne').congr' ?_)
    filter_upwards [eventually_ge_atTop {x}] with Λ hΛ
    have hx : x ∈ Λ := hΛ (Finset.mem_singleton_self x)
    have ht (ω : Site → Bool) : tension β s none a x ω = tension β s (some Λ) a x ω := by
      simp only [tension, free_none, free_some, hx, true_or, ite_true]
    simp only [Pi.div_apply, ht]
    exact (hbox Λ).symm

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Local
end
