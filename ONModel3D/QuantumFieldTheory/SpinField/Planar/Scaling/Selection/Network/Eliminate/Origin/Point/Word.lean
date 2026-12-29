module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Point.Move
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Wall.Channel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Contact.Spin
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Box.Expectation
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Ring.Profile
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Compact.Wall
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Box.Mesh
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Calibration.Physical
import ONModel3D.QuantumFieldTheory.SpinField.Critical.ReadingRadius
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! A bounded central source pairs continuously with a finite exterior
word under changes of its sites that vanish on the physical mesh. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Point

open Critical MeasureTheory Filter NonGaussian QFTInfra.Foundation Stress
open Stress.Fixed Stress.Fixed.Construction
open Stress.Fixed.Construction.ContactGrid (spinWord spinWord_bounded)
open Equator.Rigid (axialUnit)
open Recovery (location)
open scoped Topology

local notation "Ω" => SpinConfiguration 2

variable {ν : ProbabilityMeasure Ω} {S : LatticeFamily} {p : RealTest} {Q : FieldLaw 2}
    {a : ℕ → Spacing} {r : ℕ → ℕ} {R M : ℝ} {k : ℕ} {x : Config 2 k}
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (hQ : Q ∈ clusterLaws ν S p) (ha : Vanishing a)
    (hl : Tendsto (fun i => law ν S (probeUnit ν S p) (a i)) atTop (𝓝 Q))
    (hR : 0 < R) (hsmall : R < 1 / 64)
    (hr : Tendsto (fun i => (a i).val * (r i : ℝ)) atTop (𝓝 R))
    (X : ∀ i, Wall.Test (r i)) (hM : 0 ≤ M)
    (hx : ∀ᶠ i in atTop, prediction (X i).val (r i) ≤ M)
    (l : Fin k → Fin 2) (hd : Function.Injective x) (hout : ∀ j, 1 < radius (x j))

private theorem radius_choice (hR : 0 < R) (hd : Function.Injective x) :
    ∃ θ : ℝ, 0 < θ ∧ θ < R ∧ ∀ j j', j ≠ j' → 20 * θ < dist (x j) (x j') := by
  have h₀ : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have h₁ : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ j j', j ≠ j' → 20 * t < dist (x j) (x j') := by
    refine eventually_all.mpr fun j => eventually_all.mpr fun j' => ?_
    by_cases h : j = j'
    · exact .of_forall fun _ hn => (hn h).elim
    exact ((h₀.const_mul 20).eventually_lt_const
      (by simpa only [mul_zero] using dist_pos.mpr (hd.ne h))).mono fun _ ht _ => ht
  have h₂ : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  exact (h₂.and ((h₀.eventually_lt_const hR).and h₁)).exists

private theorem separated {q : ℕ → ℕ} {θ : ℝ} {u : ℕ → Fin k → Site}
    (hsmall : R < 1 / 64)
    (hr : Tendsto (fun i => (a i).val * (r i : ℝ)) atTop (𝓝 R))
    (hq : Tendsto (fun i => (a i).val * (q i : ℝ)) atTop (𝓝 θ))
    (hθR : θ < R) (hθd : ∀ j j', j ≠ j' → 20 * θ < dist (x j) (x j'))
    (hout : ∀ j, 1 < radius (x j))
    (hu : ∀ j, Tendsto (fun i => location (a i) (u i j)) atTop (𝓝 (x j))) :
    ∀ᶠ i in atTop, Gap.Compact.ApartAt (Fin.cons 0 (u i)) (Fin.cons (r i) (fun _ => q i)) := by
  let U (i : ℕ) : Fin (k + 1) → Site := Fin.cons 0 (u i)
  let P (i : ℕ) : Fin (k + 1) → ℕ := Fin.cons (r i) (fun _ => q i)
  let y : Fin (k + 1) → Point 2 := Fin.cons 0 x
  let s : Fin (k + 1) → ℝ := Fin.cons R (fun _ => θ)
  have hU (j : Fin (k + 1)) :
      Tendsto (fun i => location (a i) (U i j)) atTop (𝓝 (y j)) := by
    cases j using Fin.cases with
    | zero =>
      have h (i : ℕ) : location (a i) 0 = 0 := by funext b; simp [location]
      simpa only [U, y, Fin.cons_zero, h] using
        (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : Point 2)) atTop (𝓝 0))
    | succ j =>
      simpa only [U, y, Fin.cons_succ] using hu j
  have hP (j : Fin (k + 1)) :
      Tendsto (fun i => (a i).val * (P i j : ℝ)) atTop (𝓝 (s j)) := by
    cases j using Fin.cases with
    | zero => simpa only [P, s, Fin.cons_zero] using hr
    | succ j => simpa only [P, s, Fin.cons_succ] using hq
  have hcross (j : Fin k) : 10 * (R + θ) < ‖x j‖ := by
    have h := Collision.Ring.radius_le_two_norm (x j)
    have hj := hout j
    change 1 < Interaction.radius (x j) at hj
    linarith only [h, hj, hθR, hsmall]
  have hgap (j j' : Fin (k + 1)) (hne : j ≠ j') :
      10 * (s j + s j') < dist (y j) (y j') := by
    cases j using Fin.cases with
    | zero =>
      cases j' using Fin.cases with
      | zero => exact (hne rfl).elim
      | succ j' => simpa only [s, y, Fin.cons_zero, Fin.cons_succ, dist_zero_left] using hcross j'
    | succ j =>
      cases j' using Fin.cases with
      | zero =>
        simpa only [s, y, Fin.cons_zero, Fin.cons_succ, dist_zero_right, add_comm θ R]
          using hcross j
      | succ j' =>
        simp only [s, y, Fin.cons_succ]
        have he : 10 * (θ + θ) = 20 * θ := by ring
        rw [he]
        exact hθd _ _ (fun h => hne (congrArg Fin.succ h))
  change ∀ᶠ i in atTop, ∀ ⦃j j' : Fin (k + 1)⦄, j ≠ j' →
    10 * ((P i j : ℝ) + P i j') < dist (U i j) (U i j')
  have he : ∀ᶠ i in atTop, ∀ j j' : Fin (k + 1), j ≠ j' →
      10 * ((P i j : ℝ) + P i j') < dist (U i j) (U i j') := by
    refine eventually_all.mpr fun j => eventually_all.mpr fun j' => ?_
    by_cases h : j = j'
    · exact .of_forall fun _ hn => (hn h).elim
    refine ((((hP j).add (hP j')).const_mul 10).eventually_lt
      ((hU j).dist (hU j')) (hgap j j' h)).mono fun i hi _ => ?_
    apply (mul_lt_mul_iff_right₀ (a i).property).mp
    calc
      _ = 10 * ((a i).val * (P i j : ℝ) + (a i).val * (P i j' : ℝ)) := by ring
      _ < dist (location (a i) (U i j)) (location (a i) (U i j')) := hi
      _ ≤ _ := dist_position_le _ _ _
  exact he.mono fun _ hi _ _ h => hi _ _ h

private def localSpin (z : Spacing → Spacing) (b : Spacing) (c : Fin 2) : Observable :=
  fun σ => (z b).val * (σ 0).val c

private theorem localSpin_local (z : Spacing → Spacing) (b : Spacing) (c : Fin 2) (q : ℕ) :
    DependsOn (localSpin z b c) (box q : Set Site) := by
  intro σ τ h
  have h0 : (0 : Site) ∈ (box q : Set Site) := mem_box_norm.mpr (by simp)
  simp only [localSpin, h 0 h0]

private theorem product_bound {q : ℕ → ℕ} {u : ℕ → Fin k → Site}
    (hν : IsFreeBoundaryState betaChi ν) (X : ∀ i, Wall.Test (r i)) (hM : 0 ≤ M)
    (hx : ∀ᶠ i in atTop, prediction (X i).val (r i) ≤ M)
    (hsize : ∀ᶠ i in atTop, 1 ≤ r i ∧ 1 ≤ q i)
    (hsep : ∀ᶠ i in atTop, Gap.Compact.ApartAt (Fin.cons 0 (u i))
      (Fin.cons (r i) (fun _ => q i)))
    (E : ℕ → Fin k → Observable) (hb : ∀ᶠ i in atTop, ∀ j, IsBoundedObservable (E i j))
    (he : ∀ᶠ i in atTop, ∀ j, DependsOn (E i j) (box (q i) : Set Site)) :
    ∃ C ≥ (0 : ℝ), ∀ᶠ i in atTop,
      |∫ σ, (X i).val σ * ∏ j, E i j (StatisticalMechanics.shift (u i j) σ) ∂ν.toMeasure| ≤
        C * ∏ j, prediction (E i j) (q i) := by
  obtain ⟨C, hC, hc⟩ := Box.expectation_product
  have hC₀ : 0 ≤ C := zero_le_one.trans hC
  refine ⟨C^(k+1)*M, by positivity, ?_⟩
  filter_upwards [hx, hsize, hsep, hb, he] with i hi hs hg hbounded hlocal
  let G : Fin (k+1) → Observable := Fin.cons (X i).val (E i)
  let o : Fin (k+1) → Site := Fin.cons 0 (u i)
  let d : Fin (k+1) → ℕ := Fin.cons (r i) (fun _ => q i)
  have hd (j : Fin (k+1)) : 1 ≤ d j := by
    cases j using Fin.cases with
    | zero => simpa only [d, Fin.cons_zero] using hs.1
    | succ j => simpa only [d, Fin.cons_succ] using hs.2
  have hG (j : Fin (k+1)) : IsBoundedObservable (G j) := by
    cases j using Fin.cases with
    | zero => exact (X i).property.1
    | succ j => exact hbounded j
  have hdG (j : Fin (k+1)) : DependsOn (G j) (box (d j) : Set Site) := by
    cases j using Fin.cases with
    | zero => exact (X i).property.2
    | succ j => exact hlocal j
  have hz (σ : Ω) : StatisticalMechanics.shift 0 σ = σ := by
    funext x
    simp only [StatisticalMechanics.shift, zero_add]
  have h := hc hν Finset.univ o d (fun j _ => hd j) (fun _ _ _ _ hj => hg.disjoint hj)
    G (fun j _ => hG j) (fun j _ => hdG j)
  simp only [Finset.card_univ, Fintype.card_fin, Fin.prod_univ_succ, G, o, d,
    Fin.cons_zero, Fin.cons_succ, hz] at h
  refine h.trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right hi (Finset.prod_nonneg fun _ _ => prediction_nonneg _ _))
    (pow_nonneg hC₀ _)

private def pairing (hν : IsFreeBoundaryState betaChi ν) (X : ∀ i, Wall.Test (r i))
    (l : Fin k → Fin 2) (u : ℕ → Fin k → Site) (i : ℕ) : ℝ :=
  ∫ σ, (X i).val σ * spinWord (axialUnit hν) (a i) l (u i) σ ∂ν.toMeasure

include hν hS hp hQ ha hl hR hsmall hr X hM hx l hd hout in
/-- Pairings of separated exterior words with a central source remain
bounded along every realizing mesh sequence. -/
theorem word_bound {u : ℕ → Fin k → Site}
    (hu : ∀ j, Tendsto (fun i => location (a i) (u i j)) atTop (𝓝 (x j))) :
    ∃ B : ℝ, ∀ᶠ i in atTop,
      |∫ σ, (X i).val σ * spinWord (axialUnit hν) (a i) l (u i) σ ∂ν.toMeasure| ≤ B := by
  obtain ⟨θ, hθ, hθR, hθd⟩ := radius_choice hR hd
  let q (i : ℕ) := Thermal.Reheat.distance (a i) θ
  have hq : Tendsto (fun i => (a i).val * (q i : ℝ)) atTop (𝓝 θ) :=
    Thermal.Reheat.distance_limit ha hθ
  have hsize := ((tendsto_radius_steps ha hR hr).eventually_ge_atTop 1).and
    ((Thermal.Reheat.distance_top ha hθ).eventually_ge_atTop 1)
  let E (i : ℕ) (j : Fin k) := localSpin (axialUnit hν) (a i) (l j)
  obtain ⟨C, hC, hc⟩ := product_bound hν X hM hx hsize
    (separated hsmall hr hq hθR hθd hout hu) E
    (.of_forall fun i j => (coordinate_bounded 0 (l j)).smul (axialUnit hν (a i)).val)
    (.of_forall fun i j => localSpin_local _ _ _ _)
  obtain ⟨B, hB, hleg⟩ := Sample.leg hν hS hp hQ hθ
  refine ⟨C * B^k, ?_⟩
  filter_upwards [hc, hleg ha hl hq] with i hi hj
  have hword (σ : Ω) : (∏ j, E i j (StatisticalMechanics.shift (u i j) σ)) =
      spinWord (axialUnit hν) (a i) l (u i) σ := by
    simp only [E, localSpin, StatisticalMechanics.shift, add_zero, spinWord]
  simp only [hword] at hi
  refine hi.trans (mul_le_mul_of_nonneg_left ?_ hC)
  simpa only [Fin.prod_const] using
    (Finset.prod_le_prod₀ (s := (Finset.univ : Finset (Fin k)))
      (fun j _ => prediction_nonneg (E i j) (q i)) (fun j _ => hj (l j)))

include hν hS hp hQ ha hl hR hsmall hr X hM hx l hd hout in
private theorem replace {u : ℕ → Fin k → Site} {v : ℕ → Site} (j : Fin k)
    (hu : ∀ b, Tendsto (fun i => location (a i) (u i b)) atTop (𝓝 (x b)))
    (hv : Tendsto (fun i => location (a i) (v i)) atTop (𝓝 (x j))) :
    Tendsto (fun i => pairing hν (a := a) X l u i -
      pairing hν (a := a) X l (fun i => Function.update (u i) j (v i)) i) atTop (𝓝 0) := by
  classical
  obtain ⟨θ, hθ, hθR, hθd⟩ := radius_choice hR hd
  let q (i : ℕ) := Thermal.Reheat.distance (a i) θ
  have hq : Tendsto (fun i => (a i).val * (q i : ℝ)) atTop (𝓝 θ) :=
    Thermal.Reheat.distance_limit ha hθ
  have hsize := ((tendsto_radius_steps ha hR hr).eventually_ge_atTop 1).and
    ((Thermal.Reheat.distance_top ha hθ).eventually_ge_atTop 1)
  let w (i : ℕ) : Site := v i - u i j
  have hw : Tendsto (fun i => location (a i) (w i)) atTop (𝓝 0) := by
    refine (by simpa only [sub_self] using hv.sub (hu j) :
      Tendsto (fun i => location (a i) (v i) - location (a i) (u i j)) atTop (𝓝 0)).congr ?_
    intro i
    funext b
    simp only [w, location, Pi.sub_apply, Int.cast_sub, mul_sub]
  have hzero : Tendsto (fun i => location (a i) 0) atTop (𝓝 0) := by
    have he (i : ℕ) : location (a i) 0 = 0 := by funext b; simp [location]
    simpa only [he] using (tendsto_const_nhds :
      Tendsto (fun _ : ℕ => (0 : Point 2)) atTop (𝓝 0))
  let D (i : ℕ) : Observable := fun σ => (axialUnit hν (a i)).val *
    ((σ 0).val (l j) - (σ (w i)).val (l j))
  let U (i : ℕ) (b : Fin k) := localSpin (axialUnit hν) (a i) (l b)
  let E (i : ℕ) : Fin k → Observable := Function.update (U i) j (D i)
  have hD (i : ℕ) : IsBoundedObservable (D i) :=
    ((coordinate_bounded 0 (l j)).sub (coordinate_bounded (w i) (l j))).smul _
  have hf : ∀ᶠ i in atTop, w i ∈ (box (q i) : Set Site) := by
    have hm := hw.norm
    rw [norm_zero] at hm
    filter_upwards [hm.eventually_lt hq hθ] with i hi
    have hnorm : ‖location (a i) (w i)‖ = (a i).val * ‖w i‖ := norm_sample_site _ _
    exact mem_box_norm.mpr (le_of_mul_le_mul_left (hnorm ▸ hi.le) (a i).property)
  have hb : ∀ᶠ i in atTop, ∀ b, IsBoundedObservable (E i b) := .of_forall fun i b => by
    by_cases h : b = j
    · subst b
      simpa only [E, Function.update_self] using hD i
    · rw [show E i b = U i b from Function.update_of_ne h ..]
      exact (coordinate_bounded 0 (l b)).smul (axialUnit hν (a i)).val
  have he : ∀ᶠ i in atTop, ∀ b, DependsOn (E i b) (box (q i) : Set Site) := by
    filter_upwards [hf] with i hi b
    by_cases h : b = j
    · subst b
      simp only [E, Function.update_self]
      intro σ τ hστ
      have h0 : (0 : Site) ∈ (box (q i) : Set Site) := mem_box_norm.mpr (by simp)
      simp only [D, hστ 0 h0, hστ (w i) hi]
    · simpa only [E, Function.update_of_ne h] using localSpin_local (axialUnit hν) (a i) (l b) (q i)
  obtain ⟨C, hC, hc⟩ := product_bound hν X hM hx hsize
    (separated hsmall hr hq hθR hθd hout hu) E hb he
  obtain ⟨B, hB, hleg⟩ := Sample.leg hν hS hp hQ hθ
  have hreplace := move hν hS hp hQ ha hl hθ hq hzero hw (l j)
  have hlimit : Tendsto (fun i => (C * ∏ _b ∈ Finset.univ.erase j, B) *
      prediction (D i) (q i)) atTop (𝓝 0) := by
    simpa only [mul_zero] using hreplace.const_mul (C * ∏ _b ∈ Finset.univ.erase j, B)
  rw [tendsto_iff_dist_tendsto_zero]
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlimit
    (.of_forall fun _ => dist_nonneg) ?_
  filter_upwards [hc, hleg ha hl hq] with i hi hbi
  let Y (s : Fin k → Site) : Observable := fun σ => (X i).val σ * spinWord
    (axialUnit hν) (a i) l s σ
  have hY (s : Fin k → Site) : Integrable (Y s) ν.toMeasure :=
    ((X i).property.1.mul (spinWord_bounded _ _ _ _)).integrable ν
  have hsplit : (fun σ => Y (u i) σ - Y (Function.update (u i) j (v i)) σ) =
      fun σ => (X i).val σ * ∏ b, E i b (StatisticalMechanics.shift (u i b) σ) := by
    funext σ
    let f (b : Fin k) := (axialUnit hν (a i)).val * (σ (u i b)).val (l b)
    let g := (axialUnit hν (a i)).val * (σ (v i)).val (l j)
    have hF : (fun b => E i b (StatisticalMechanics.shift (u i b) σ)) =
        Function.update f j (f j - g) := by
      funext b
      by_cases h : b = j
      · subst b
        simp only [E, Function.update_self, D, StatisticalMechanics.shift, add_zero, w,
          add_sub_cancel, f, g, mul_sub]
      · simp only [E, Function.update_of_ne h, U, localSpin, StatisticalMechanics.shift, add_zero, f]
    have hV : (fun b => (axialUnit hν (a i)).val *
        (σ (Function.update (u i) j (v i) b)).val (l b)) = Function.update f j g := by
      funext b
      by_cases h : b = j
      · subst b
        simp only [Function.update_self, g]
      · simp only [Function.update_of_ne h, f]
    change (X i).val σ * (∏ b, f b) -
      (X i).val σ * (∏ b, (axialUnit hν (a i)).val *
        (σ (Function.update (u i) j (v i) b)).val (l b)) = _
    rw [hV, hF, Finset.prod_update_of_mem (Finset.mem_univ j),
      Finset.prod_update_of_mem (Finset.mem_univ j),
      ← Finset.prod_erase_mul _ f (Finset.mem_univ j)]
    simp only [Finset.sdiff_singleton_eq_erase]
    ring
  have hdiff : pairing hν (a := a) X l u i -
      pairing hν (a := a) X l (fun i => Function.update (u i) j (v i)) i =
      ∫ σ, (X i).val σ * ∏ b, E i b (StatisticalMechanics.shift (u i b) σ) ∂ν.toMeasure := by
    rw [← hsplit]
    exact (integral_sub (hY _) (hY _)).symm
  rw [Real.dist_eq, sub_zero, hdiff]
  refine hi.trans ?_
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ j)]
  have hother : (∏ b ∈ Finset.univ.erase j, prediction (E i b) (q i)) ≤
      ∏ _b ∈ Finset.univ.erase j, B := by
    refine Finset.prod_le_prod₀ (fun _ _ => prediction_nonneg _ _) fun b hb => ?_
    rw [show E i b = U i b from Function.update_of_ne (Finset.ne_of_mem_erase hb) ..]
    exact hbi (l b)
  have hs : prediction (E i j) (q i) = prediction (D i) (q i) := by
    simp only [E, Function.update_self]
  rw [hs, mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right hother (prediction_nonneg _ _)) hC

include hν hS hp hQ ha hl hR hsmall hr X hM hx l hd hout in
/-- Two arrays of exterior sites approaching the same separated
configuration have the same asymptotic pairing with the central source. -/
theorem word_limit {u v : ℕ → Fin k → Site}
    (hu : ∀ j, Tendsto (fun i => location (a i) (u i j)) atTop (𝓝 (x j)))
    (hv : ∀ j, Tendsto (fun i => location (a i) (v i j)) atTop (𝓝 (x j))) :
    Tendsto (fun i =>
      (∫ σ, (X i).val σ * spinWord (axialUnit hν) (a i) l (u i) σ ∂ν.toMeasure) -
      (∫ σ, (X i).val σ * spinWord (axialUnit hν) (a i) l (v i) σ ∂ν.toMeasure))
      atTop (𝓝 0) := by
  classical
  let w (s : Finset (Fin k)) (i : ℕ) (b : Fin k) := if b ∈ s then v i b else u i b
  have hw (s : Finset (Fin k)) (b : Fin k) :
      Tendsto (fun i => location (a i) (w s i b)) atTop (𝓝 (x b)) := by
    by_cases h : b ∈ s
    · simpa only [w, ite_eq_left h] using hv b
    · simpa only [w, ite_eq_right h] using hu b
  have h (s : Finset (Fin k)) : Tendsto
      (fun i => pairing hν (a := a) X l u i - pairing hν (a := a) X l (w s) i)
      atTop (𝓝 0) := by
    induction s using Finset.induction_on with
    | empty =>
      simp only [w, Finset.notMem_empty, ite_false, sub_self]
      exact tendsto_const_nhds
    | insert j s hjs ih =>
      have he : (fun i => Function.update (w s i) j (v i j)) = w (insert j s) := by
        funext i b
        by_cases hb : b = j
        · subst b
          simp [w]
        · simp only [w, Function.update_of_ne hb, Finset.mem_insert, hb, false_or]
      have hh := replace hν hS hp hQ ha hl hR hsmall hr X hM hx l hd hout j (hw s) (hv j)
      rw [he] at hh
      have hi := ih.add hh
      rw [zero_add] at hi
      exact hi.congr fun _ => by ring
  simpa only [w, Finset.mem_univ, ite_true, pairing] using h Finset.univ

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Point
end
