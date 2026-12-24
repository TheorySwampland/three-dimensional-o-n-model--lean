module

public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Angle.Window
import Mathlib.Tactic

/-! Averaging the angle integration over all offsets of the cubes. For a
periodic table the positions are equidistributed over the residue classes,
uniform-phase-diagram/center/frequency.md, lines 150–156. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Angle

open MeasureTheory Filter PhaseDiagram LeeYang

section Residue

variable {T : Type} [AddCommGroup T] [Fintype T] {p : Site →+ T} {r m : ℕ}

/-- The representative of a residue class with coordinates below the period. -/
def lift (r : ℕ) (θ : Fin 3 → ZMod r) : Site := fun k => ((θ k).val : ℤ)

/-- A table with period `r` in every coordinate direction. -/
def Periodic (r : ℕ) (a : Site × Fin 3 → ℝ) : Prop :=
  ∀ (x z : Site) (k : Fin 3), a (x + (r : ℤ) • z, k) = a (x, k)

theorem Periodic.congr {a : Site × Fin 3 → ℝ} (ha : Periodic r a) {x y : Site}
    (h : ∀ k, (r : ℤ) ∣ x k - y k) (k : Fin 3) : a (x, k) = a (y, k) := by
  choose z hz using h
  have he : x = y + (r : ℤ) • z := funext fun l => by
    rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul, ← hz]
    ring
  rw [he, ha]

variable (hp : Function.Surjective p) (hr : ∀ x, p x = 0 → ∀ k, (r : ℤ) ∣ x k)
include hp hr

omit [Fintype T] in
theorem restrict_descend [NeZero r] {a : Site × Fin 3 → ℝ} (ha : Periodic r a) (x : T) :
    restrict p m (descend p a) x = cubeTable a m (lift r (residue p r x)) := by
  funext b
  refine ha.congr (fun k => ?_) b.val.2
  have h1 : ((Function.invFun (fun y => p y) (x + p b.val.1) k : ℤ) : ZMod r) =
      residue p r x k + ((b.val.1 k : ℤ) : ZMod r) := residue_add hp hr x b.val.1 k
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub]
  refine sub_eq_zero.mpr (h1.trans ?_)
  rw [Pi.add_apply, Int.cast_add]
  simp [lift]

/-- The residue classes are equidistributed. -/
theorem sum_residue [NeZero r] (G : (Fin 3 → ZMod r) → ℝ) :
    (∑ x : T, G (residue p r x)) = Fintype.card T / (r:ℝ)^3 * ∑ θ, G θ := by
  classical
  have hr0 : 0 < r := Nat.pos_of_ne_zero (NeZero.ne r)
  have hc (θ : Fin 3 → ZMod r) :
      ((Finset.univ.filter fun x => residue p r x = θ).card : ℝ) = Fintype.card T / (r:ℝ)^3 := by
    have h := card_offset r hp hr hr0 θ
    rw [Fintype.card_subtype] at h
    rw [eq_div_iff (by positivity)]
    exact_mod_cast h
  rw [← Finset.sum_fiberwise Finset.univ (residue p r) fun x => G (residue p r x), Finset.mul_sum]
  refine Finset.sum_congr rfl fun θ _ => ?_
  rw [Finset.sum_congr rfl fun x hx => by rw [(Finset.mem_filter.mp hx).2], Finset.sum_const,
    nsmul_eq_mul, hc]

end Residue

variable {N : ℕ+} {i j : Fin N} {β : ℝ}

/-- The positivity of the twisted partition functions, an input from the
expansion of the angles in integer currents. -/
def RatioPositive (N : ℕ+) (β : ℝ) (i j : Fin N) : Prop :=
  ∀ (T : Type) [AddCommGroup T] [Fintype T] (p : Site →+ T) (a : T × Fin 3 → ℝ),
    0 < ratio Prod.fst (target p) (fun _ => β) i j (action (N := N) β p) a

variable {m r : ℕ}

/-- The gain for one offset of the cubes. -/
theorem gain_le_offset (h : i ≠ j) (hβ : 0 ≤ β) (hq : RatioPositive N β i j) (hm : 2 ≤ m)
    {T : Type} [AddCommGroup T] [Fintype T] {p : Site →+ T} (hp : Function.Surjective p)
    (hd : ∀ x, p x = 0 → ∀ k, (m : ℤ) ∣ x k) {a : T × Fin 3 → ℝ} (ha : ∀ e, |a e| ≤ 1)
    {t : ℝ} (ht : 0 ≤ t) (hb : 36 * (t * ((β + 1) * m^3)) ≤ 1) (Λ : ℝ) (o : Fin 3 → ZMod m) :
    torusGain (N := N) β p i j (fun e => t * a e) ≤
      Fintype.card T * (36 * β * t^2 / m + 29700 * (β + 1)^3 * t^3 * m^6) +
        Real.log (mean (action (N := N) β p) fun σ => Real.exp (t^2 / 2 *
          ∑ x ∈ Finset.univ.filter (fun x => residue p m x = o),
            reading β h m Λ (restrict p m a x) (σ ∘ chart p m x))) := by
  classical
  have h1 := ratio_le (N := N) (i := i) (j := j) hp hd h hβ hm o a ha ht hb Λ
  have hs (σ : T → Spin N) : (∑ x : {t : T // residue p m t = o},
      reading β h m Λ (restrict p m a x.val) (σ ∘ chart p m x.val)) =
      ∑ x ∈ Finset.univ.filter (fun x => residue p m x = o),
        reading β h m Λ (restrict p m a x) (σ ∘ chart p m x) :=
    (Finset.sum_subtype (p := fun x => residue p m x = o)
      (Finset.univ.filter fun x => residue p m x = o)
      (fun x => ⟨fun hx => (Finset.mem_filter.mp hx).2,
        fun hx => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩⟩)
      (fun x => reading β h m Λ (restrict p m a x) (σ ∘ chart p m x))).symm
  simp only [hs] at h1
  have h0 := hq T p fun e => t * a e
  rw [abs_of_pos h0] at h1
  have hM : 0 < mean (action (N := N) β p) fun σ => Real.exp (t^2 / 2 *
      ∑ x ∈ Finset.univ.filter (fun x => residue p m x = o),
        reading β h m Λ (restrict p m a x) (σ ∘ chart p m x)) :=
    pos_of_mul_pos_right (h0.trans_le h1) (Real.exp_pos _).le
  have hl := Real.log_le_log h0 h1
  rwa [Real.log_mul (Real.exp_pos _).ne' hM.ne', Real.log_exp] at hl

/-- The average over the offsets for a table with a finite period. The window
estimate is only used for the readings of this table at the given rotation,
with an arbitrary error `W` per site. -/
theorem gain_le_average_of_window (h : i ≠ j) (hβ : 0 < β) (hz : spontaneousMagnetization N β = 0)
    (hq : RatioPositive N β i j) (hm : 2 ≤ m) [NeZero r] {a : Site × Fin 3 → ℝ}
    (ha : ∀ e, |a e| ≤ 1) (hr : Periodic r a) (c : Covering) {t : ℝ} (ht : 0 < t)
    (hb : 36 * (t * ((β + 1) * m^3)) ≤ 1) {Λ W : ℝ}
    (hw : ∀ ε > 0, ∀ᶠ n in atTop, ∀ (P : Finset (c.Cell n)) (τ : c.Cell n → Fin 3 → ZMod r),
      (∀ x ∈ P, ∀ y ∈ P, x ≠ y → ∀ u v, chart (c.map n) m x u ≠ chart (c.map n) m y v) →
        Real.log (mean (action (N := N) β (c.map n)) fun σ => Real.exp (t^2 / 2 *
          ∑ x ∈ P, reading β h m Λ (cubeTable a m (lift r (τ x))) (σ ∘ chart (c.map n) m x))) ≤
        t^2 / 2 * (∑ x ∈ P, mean (action (N := N) β (c.map n)) fun σ =>
          reading β h m Λ (cubeTable a m (lift r (τ x))) (σ ∘ chart (c.map n) m x)) +
          Fintype.card (c.Cell n) * (W + ε)) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ n in atTop, torusGain (N := N) β (c.map n) i j (fun e => t * descend (c.map n) a e) ≤
      Fintype.card (c.Cell n) * (36 * β * t^2 / m + 29700 * (β + 1)^3 * t^3 * m^6 +
        W + t^2 / 2 * ((m:ℝ)^3)⁻¹ *
          (((r:ℝ)^3)⁻¹ * ∑ θ : Fin 3 → ZMod r,
            refer N β m (reading β h m Λ (cubeTable a m (lift r θ)))) + η) := by
  classical
  let Y (θ : Fin 3 → ZMod r) := reading (N := N) β h m Λ (cubeTable a m (lift r θ))
  have hm0 : 0 < m := by omega
  have : NeZero m := ⟨hm0.ne'⟩
  have hr0 : 0 < r := Nat.pos_of_ne_zero (NeZero.ne r)
  have cY (θ) : Continuous (Y θ) := continuous_reading β h m Λ _
  have hη2 : 0 < η / 2 := by linarith
  have hη3 : 0 < η / t^2 := by positivity
  have e1 := hw (η/2) hη2
  have e2 : ∀ᶠ n in atTop, ∀ θ, mean (action (N := N) β (c.map n))
      (fun σ => Y θ (σ ∘ chart (c.map n) m 0)) ≤ refer N β m (Y θ) + η / t^2 := by
    rw [eventually_all]
    intro θ
    exact ((tendsto_mean_cube hβ hz c m (cY θ)).eventually
      (eventually_lt_nhds (by linarith : refer N β m (Y θ) < refer N β m (Y θ) + η / t^2))).mono
        fun n hn => hn.le
  filter_upwards [e1, e2, c.fine m hm0, c.fine r hr0] with n h1 h2 h3 h4
  let T := c.Cell n
  let p := c.map n
  have hsp : Function.Surjective p := c.surjective n
  let τ (x : T) := residue p r x
  let E := 36 * β * t^2 / m + 29700 * (β + 1)^3 * t^3 * m^6
  let G := torusGain (N := N) β p i j (fun e => t * descend p a e)
  let P (o : Fin 3 → ZMod m) := Finset.univ.filter fun x : T => residue p m x = o
  have hY (x : T) : reading (N := N) β h m Λ (restrict p m (descend p a) x) = Y (τ x) := by
    rw [restrict_descend hsp h4 hr]
  have ho (o : Fin 3 → ZMod m) : G ≤ Fintype.card T * (E + W + η / 2) +
      t^2/2 * ∑ x ∈ P o, (refer N β m (Y (τ x)) + η / t^2) := by
    have g1 := gain_le_offset (N := N) h hβ.le hq hm hsp h3 (a := descend p a)
      (fun e => ha _) ht.le hb Λ o
    simp only [hY] at g1
    have g2 := h1 (P o) τ fun x hx y hy hxy u v he => hxy
      (position_unique hsp h3 (((Finset.mem_filter.mp hx).2).trans
        ((Finset.mem_filter.mp hy).2).symm) u.property v.property he).2
    have g3 : (∑ x ∈ P o, mean (action (N := N) β p) fun σ => Y (τ x) (σ ∘ chart p m x)) ≤
        ∑ x ∈ P o, (refer N β m (Y (τ x)) + η / t^2) := by
      refine Finset.sum_le_sum fun x _ => ?_
      have := h2 (τ x)
      rw [mean_chart p m (cY (τ x)) 0] at this
      rwa [mean_chart p m (cY (τ x)) x]
    have g4 := mul_le_mul_of_nonneg_left g3 (by positivity : 0 ≤ t^2/2)
    have g5 := g1.trans (add_le_add le_rfl (g2.trans (add_le_add g4 le_rfl)))
    refine g5.trans (le_of_eq ?_)
    simp only [E]
    ring
  have hsum := Finset.sum_le_sum fun o (_ : o ∈ (Finset.univ : Finset (Fin 3 → ZMod m))) => ho o
  have hcard : (Fintype.card (Fin 3 → ZMod m) : ℝ) = (m:ℝ)^3 := by
    simp [ZMod.card]
  have hfib : (∑ o : Fin 3 → ZMod m, ∑ x ∈ P o, (refer N β m (Y (τ x)) + η / t^2)) =
      ∑ x : T, (refer N β m (Y (τ x)) + η / t^2) := Finset.sum_fiberwise _ _ _
  have hlin (K : ℝ) (S : (Fin 3 → ZMod m) → ℝ) : (∑ o, (K + t^2/2 * S o)) =
      (m:ℝ)^3 * K + t^2/2 * ∑ o, S o := by
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard,
      Finset.mul_sum]
  rw [hlin, hfib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard, Finset.sum_add_distrib,
    sum_residue (T := T) hsp h4 fun θ => refer N β m (Y θ), Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul] at hsum
  have hm3 : (0:ℝ) < (m:ℝ)^3 := by positivity
  have hm1 : (1:ℝ) ≤ (m:ℝ)^3 := one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ m))
  have hT : (0:ℝ) ≤ Fintype.card T := Nat.cast_nonneg _
  have hfin : (m:ℝ)^3 * G ≤ (m:ℝ)^3 * (Fintype.card T * (E + W + t^2 / 2 * ((m:ℝ)^3)⁻¹ *
      (((r:ℝ)^3)⁻¹ * ∑ θ : Fin 3 → ZMod r, refer N β m (Y θ)) + η)) := by
    refine hsum.trans ?_
    have hx : t^2 / 2 * (Fintype.card T * (η / t^2)) = Fintype.card T * (η / 2) := by
      field_simp
    have hy : Fintype.card T * (η / 2) ≤ (m:ℝ)^3 * (Fintype.card T * (η / 2)) :=
      le_mul_of_one_le_left (by positivity) hm1
    have hz : (m:ℝ)^3 * (Fintype.card T * (E + W + t^2 / 2 * ((m:ℝ)^3)⁻¹ *
        (((r:ℝ)^3)⁻¹ * ∑ θ : Fin 3 → ZMod r, refer N β m (Y θ)) + η)) =
        (m:ℝ)^3 * (Fintype.card T * (E + W + η / 2)) + t^2 / 2 * (Fintype.card T / (r:ℝ)^3 *
          ∑ θ : Fin 3 → ZMod r, refer N β m (Y θ)) + (m:ℝ)^3 * (Fintype.card T * (η / 2)) := by
      field_simp
      ring
    rw [hz]
    linarith
  exact le_of_mul_le_mul_left hfin hm3

/-- The average over the offsets, with the window estimate inserted. -/
theorem gain_le_average (h : i ≠ j) (hβ : 0 < β) (hz : spontaneousMagnetization N β = 0)
    (hq : RatioPositive N β i j) (hm : 2 ≤ m) [NeZero r] {a : Site × Fin 3 → ℝ}
    (ha : ∀ e, |a e| ≤ 1) (hr : Periodic r a) (c : Covering) {t : ℝ} (ht : 0 < t)
    (hb : 36 * (t * ((β + 1) * m^3)) ≤ 1) {Λ A C ς κ : ℝ} (hΛ : 0 ≤ Λ) (hA : 3 * β * m^3 + Λ ≤ A)
    (hς : 0 < ς) (hς1 : ς ≤ 1) (hκ : 0 < κ) (hκ1 : κ ≤ 1) (hs : C * (t^2 / 2) * A ≤ ς^2 * κ)
    (hw : ∀ (c : Covering) (m : ℕ) (Θ : Type) [Finite Θ]
      (Y : Θ → (↥(cube m) → Spin N) → ℝ) (A s ς κ : ℝ), 0 < m → 0 < A → 0 < s → 0 < ς → ς ≤ 1 →
      0 < κ → κ ≤ 1 → C * s * A ≤ ς^2 * κ → (∀ θ, Continuous (Y θ)) →
      (∀ θ, PlaneReading i j (Y θ)) → (∀ θ ω, |Y θ ω| ≤ A) → ∀ ε > 0, ∀ᶠ n in atTop,
        ∀ (P : Finset (c.Cell n)) (τ : c.Cell n → Θ),
          (∀ x ∈ P, ∀ y ∈ P, x ≠ y → ∀ u v, chart (c.map n) m x u ≠ chart (c.map n) m y v) →
          Real.log (mean (action (N := N) β (c.map n)) fun σ =>
            Real.exp (s * ∑ x ∈ P, Y (τ x) (σ ∘ chart (c.map n) m x))) ≤
          s * (∑ x ∈ P, mean (action (N := N) β (c.map n)) fun σ =>
            Y (τ x) (σ ∘ chart (c.map n) m x)) +
            Fintype.card (c.Cell n) * (C * windowError m A s ς κ + ε)) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ n in atTop, torusGain (N := N) β (c.map n) i j (fun e => t * descend (c.map n) a e) ≤
      Fintype.card (c.Cell n) * (36 * β * t^2 / m + 29700 * (β + 1)^3 * t^3 * m^6 +
        C * windowError m A (t^2/2) ς κ + t^2 / 2 * ((m:ℝ)^3)⁻¹ *
          (((r:ℝ)^3)⁻¹ * ∑ θ : Fin 3 → ZMod r,
            refer N β m (reading β h m Λ (cubeTable a m (lift r θ)))) + η) := by
  have hm0 : 0 < m := by omega
  have hA0 : 0 < A := by
    have hmr : (0:ℝ) < m := by exact_mod_cast hm0
    have : 0 < 3 * β * (m:ℝ)^3 := by positivity
    linarith
  exact gain_le_average_of_window h hβ hz hq hm ha hr c ht hb (hw c m (Fin 3 → ZMod r)
    (fun θ => reading β h m Λ (cubeTable a m (lift r θ))) A (t^2/2) ς κ hm0 hA0 (by positivity)
    hς hς1 hκ hκ1 hs (fun _ => continuous_reading β h m Λ _)
    (fun _ => reading_planeReading h Λ _)
    fun θ ω => (abs_reading_le h hβ.le hΛ (fun b => ha _) ω).trans hA) hη

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Angle
end
