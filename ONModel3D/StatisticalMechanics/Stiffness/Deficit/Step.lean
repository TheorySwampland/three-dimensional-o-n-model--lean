module

public import ONModel3D.StatisticalMechanics.Stiffness.Deficit.Finite
public import ONModel3D.StatisticalMechanics.Stiffness.Slab.Result
public import ONModel3D.StatisticalMechanics.FixedCenter.Large.PowerBound
public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Charge.Rate

/-! The gain of the third colour in infinite volume. The stiffness in a small
field, multiplied by one plus the rate of the column, is at most the pressure
increase at zero field, uniform-phase-diagram/ordering/deficit.md, section 3.
All errors are explicit in the sides of the column, the angle and the field. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Deficit

open MeasureTheory Filter PhaseDiagram
open LeeYang (mean)
open FixedCenter.Large (prismGain bulkRate rate curvature)
open FixedCenter.Large.Charge (rateBounded hasRate)
open QuantumFieldTheory.SpinField.Critical.Activation (fieldState fieldLaw stationary_fieldState)
open Slab (act fieldStiffness)
open scoped Topology

variable {N : ℕ+} {i j k : Fin N} {β : ℝ}


/-- The magnetization of a periodic state read at any site. -/
theorem mean_coord_eq {T : Type} [AddCommGroup T] [Fintype T] {p : Site →+ T}
    (hp : Function.Surjective p) (h : ℝ) (x : T) :
    mean (act (N := N) i Prod.fst (FixedCenter.Large.target p) (fun _ => β) fun _ => h)
      (fun σ => (σ x).val i) = magnetization (fieldState β p i h) i := by
  obtain ⟨y, rfl⟩ := hp x
  have hc : Continuous fun σ : SpinConfiguration N => (σ y).val i :=
    (EuclideanSpace.proj i).continuous.comp (continuous_subtypeVal.comp (continuous_apply y))
  have h1 : (∫ σ, (σ y).val i ∂(fieldState β p i h).toMeasure) =
      magnetization (fieldState β p i h) i := by
    rw [← Ward.mean_site (stationary_fieldState β p i h) y]
    exact (EuclideanSpace.proj (𝕜 := ℝ) i).integral_comp_comm
      ((Ward.continuous_site y).integrable_of_hasCompactSupport (.of_compactSpace _))
  rw [mean_act_eq, ← h1, fieldState, integral_periodLaw _ _ hc]
  rfl

/-- Division by the volume and the square of the angle. -/
theorem divide_step {r V ρ κ F D a ε m β q M g e E : ℝ} (hr : 0 < r) (hV : 1 ≤ V) (hρ : 0 ≤ ρ)
    (hρ1 : ρ ≤ 1) (hD : 0 ≤ D * a) (hε : 0 ≤ ε) (hκ : V * F - D * (V * a) - ε ≤ κ)
    (h : r^2 / 2 * ((1 + ρ) * κ - m * (β * V + 4 * (β * V)^2)) - 6 * q * (r^2 * V / M^2) ≤
      V * (r^2 / 2 * g) + E) (hE : E ≤ V * e) :
    (1 + ρ) * F ≤ g + 2 * (D * a + ε) + m * (β + 4 * β^2 * V) + 12 * q / M^2 + 2 / r^2 * e := by
  have hV0 : 0 < V := one_pos.trans_le hV
  refine le_of_mul_le_mul_left (a := r^2 / 2 * V) ?_ (by positivity)
  have h1 : r^2 / 2 * V * (g + 2 * (D * a + ε) + m * (β + 4 * β^2 * V) + 12 * q / M^2 +
      2 / r^2 * e) = V * (r^2 / 2 * g) + r^2 / 2 * (2 * (V * (D * a + ε))) +
        r^2 / 2 * (m * (β * V + 4 * (β * V)^2)) + 6 * q * (r^2 * V / M^2) + V * e := by
    have h2 : r^2 / 2 * V * (2 / r^2 * e) = V * e := by
      field_simp
    rw [mul_add, h2]
    ring
  have h2 := mul_le_mul_of_nonneg_left hκ (by positivity : 0 ≤ r^2 / 2 * (1 + ρ))
  have h3 : D * (V * a) + ε ≤ V * (D * a + ε) := by
    have h4 := mul_le_mul_of_nonneg_right hV hε
    linarith only [h4]
  have h4 : 0 ≤ D * (V * a) + ε := by
    have h5 := mul_nonneg hV0.le hD
    linarith only [h5, hε]
  have h5 : (1 + ρ) * (D * (V * a) + ε) ≤ 2 * (V * (D * a + ε)) :=
    mul_le_mul (by linarith only [hρ1]) h3 h4 zero_le_two
  have h6 := mul_le_mul_of_nonneg_left h5 (by positivity : 0 ≤ r^2 / 2)
  rw [h1]
  linarith only [h, h2, h6, hE]

/-- The periodic sections with a pressure increase close to the bulk value. -/
theorem exists_section (hβ : 0 ≤ β) (hij : i ≠ j) (L : ℕ) {r ε : ℝ} (hr : 0 < r) (hr1 : r ≤ 1)
    (hε : 0 < ε) : ∃ l : ℕ, 2 * L + 1 ∣ FixedCenter.Large.side l ∧ ∀ᶠ m : ℕ in atTop,
      prismGain (N := N) β i j (m + 1) (FixedCenter.Large.side l) r ≤ bulkRate β i j r + ε := by
  have h1 : ∀ᶠ l in atTop, rate β i j (FixedCenter.Large.side l) r < bulkRate β i j r + ε :=
    eventually_lt_of_limsup_lt (lt_add_of_pos_right _ hε)
      ((rateBounded hβ hij).isBounded hr hr1)
  obtain ⟨l, hl, hd⟩ := (h1.and (FixedCenter.Large.dvd_side (Nat.succ_pos (2 * L)))).exists
  exact ⟨l, dvd_of_mul_left_dvd hd,
    ((hasRate hβ hij _ r hr hr1).eventually (gt_mem_nhds hl)).mono fun _ h => h.le⟩

/-- The stiffness in a field and the pressure increase, for every column. -/
theorem exists_column_step (h3 : 3 ≤ N.val) (h4 : N.val ≤ 4) (hij : i ≠ j) (hik : i ≠ k)
    (hjk : j ≠ k) (hβ : 0 < β) (hz : spontaneousMagnetization N β = 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ (L n : ℕ) (r h V : ℝ), 0 < n → 0 < r → r ≤ 1 → 0 < h → h ≤ 1 →
      V = n * (2 * L + 1)^2 → (1 + Spectator.rate V) * fieldStiffness β i j h ≤
        bulkRate β i j r + C * ((2 * L + 1)^2 / n + h^(1/125:ℝ) * (1 + V) +
          1 / (2 + Real.log V)^2 + 1 / r^2 * (1 / n + 1 / (2 * L + 1) + h)) := by
  have h2 : 2 ≤ N.val := by omega
  obtain ⟨C₀, hC₀, hmag⟩ := FixedCenter.Large.exists_field_bound (N := N) h2
    (isCompact_singleton (x := β)) (Set.singleton_subset_iff.mpr hβ)
  let D := 256 * Twist.IsPositive.decayConst * β
  have hD : 0 < D := by
    have h5 : 0 < Twist.IsPositive.decayConst := by norm_num [Twist.IsPositive.decayConst]
    positivity
  let q := Real.exp (2 * β)
  have hq : 0 < q := Real.exp_pos _
  let C := 2 * D + C₀ * (β + 4 * β^2) + 12 * q + (88 * β + 8)
  refine ⟨C, by positivity, fun L n r h V hn hr hr1 hh hh1 hV => ?_⟩
  let l : ℝ := 2 * L + 1
  have hl : 1 ≤ l := by
    change 1 ≤ 2 * (L:ℝ) + 1
    linarith only [(Nat.cast_nonneg L : (0:ℝ) ≤ L)]
  have hl0 : 0 < l := one_pos.trans_le hl
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0:ℝ) < n := one_pos.trans_le hn1
  have hV' : V = n * l^2 := hV
  have hV1 : 1 ≤ V := by
    rw [hV']
    exact one_le_mul_of_one_le_of_one_le hn1 (one_le_pow₀ hl)
  have hV0 : 0 < V := one_pos.trans_le hV1
  obtain ⟨hρ, hρ1⟩ := Spectator.rate_bounds hV1
  let m := C₀ * h^(1/125:ℝ)
  have hh0 : 0 < h^(1/125:ℝ) := Real.rpow_pos_of_pos hh _
  have hm : 0 < m := mul_pos hC₀ hh0
  let e := β * (28 / n + 44 / l) + 4 * h
  have hmain (ε : ℝ) (hε : 0 < ε) : (1 + Spectator.rate V) * fieldStiffness β i j h ≤
      (bulkRate β i j r + ε) + 2 * (D * (l^2 / n) + ε) + m * (β + 4 * β^2 * V) +
        12 * q / (2 + Real.log V)^2 + 2 / r^2 * e := by
    obtain ⟨M, hM, hg⟩ := exists_section (N := N) (i := i) (j := j) hβ.le hij L hr hr1 hε
    obtain ⟨t, ht1, ht2, ht3⟩ := ((eventually_ribbon_ge (N := N) (i := i) (j := j) (L := L) h2 hβ hh
      hij hn (ExternalField.covering_injOn cubes) hε).and
        ((hmag β rfl hz cubes i h hh hh1).and
          (ExternalField.covering_injOn cubes (box (n + L + 1))))).exists
    have h5 := finite_step (N := N) (k := k) (g := bulkRate β i j r + ε) h3 h4 hij hik hjk hβ.le
      hh.le hr hr1 hn hm.le ht3 (fun x => by
        rw [mean_coord_eq (cubes.surjective t)]
        exact ht2) hM hg hV
    refine divide_step (D := D) (a := l^2 / n) hr hV1 hρ.le (hρ1.trans (by norm_num))
      (by positivity) hε.le ?_ h5 ?_
    · rw [← hV] at ht1
      have h6 : V * (l^2 / n) = l^4 := by
        rw [hV']
        field_simp
      rw [h6]
      exact ht1
    · have h6 : V * (β * (28 / n + 44 / l) + 4 * h) =
          β * (28 * l^2 + 44 * n * l) + 4 * h * n * l^2 := by
        rw [hV']
        field_simp
      rw [h6]
      change β * (28 * l^2 + 22 * (n + 1) * l) + 2 * h * (n + 1) * l^2 ≤ _
      have h7 : 0 ≤ β * l * (n - 1) := mul_nonneg (by positivity) (sub_nonneg.mpr hn1)
      have h8 : 0 ≤ h * l^2 * (n - 1) := mul_nonneg (by positivity) (sub_nonneg.mpr hn1)
      linarith only [h7, h8]
  have h5 : (1 + Spectator.rate V) * fieldStiffness β i j h ≤ bulkRate β i j r +
      2 * (D * (l^2 / n)) + m * (β + 4 * β^2 * V) + 12 * q / (2 + Real.log V)^2 + 2 / r^2 * e := by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    have h6 := hmain (ε / 3) (by positivity)
    linarith only [h6]
  refine h5.trans ?_
  let a₁ := l^2 / n
  let a₂ := h^(1/125:ℝ) * (1 + V)
  let a₃ := 1 / (2 + Real.log V)^2
  let a₄ := 1 / r^2 * (1 / n + 1 / l + h)
  have p1 : 0 ≤ a₁ := by positivity
  have p2 : 0 ≤ a₂ := by positivity
  have p3 : 0 ≤ a₃ := by positivity
  have p4 : 0 ≤ a₄ := by positivity
  have b2 : m * (β + 4 * β^2 * V) ≤ C₀ * (β + 4 * β^2) * a₂ := by
    have h6 : 0 ≤ C₀ * h^(1/125:ℝ) * (β * V + 4 * β^2) := by positivity
    have h7 : C₀ * (β + 4 * β^2) * a₂ = m * (β + 4 * β^2 * V) +
        C₀ * h^(1/125:ℝ) * (β * V + 4 * β^2) := by
      simp only [a₂, m]
      ring
    linarith only [h6, h7]
  have b3 : 12 * q / (2 + Real.log V)^2 = 12 * q * a₃ := by
    simp only [a₃]
    ring
  have b4 : 2 / r^2 * e ≤ (88 * β + 8) * a₄ := by
    have h6 : (88 * β + 8) * a₄ - 2 / r^2 * e =
        1 / r^2 * (32 * β / n + 88 * β * h + 8 / n + 8 / l) := by
      simp only [a₄, e]
      ring
    have h7 : 0 ≤ 1 / r^2 * (32 * β / n + 88 * β * h + 8 / n + 8 / l) := by positivity
    linarith only [h6, h7]
  have c1 : 0 ≤ C₀ * (β + 4 * β^2) := by positivity
  change _ ≤ bulkRate β i j r + (2 * D + C₀ * (β + 4 * β^2) + 12 * q + (88 * β + 8)) *
    (a₁ + a₂ + a₃ + a₄)
  have d1 := mul_nonneg hD.le p2
  have d2 := mul_nonneg hD.le p3
  have d3 := mul_nonneg hD.le p4
  have d4 := mul_nonneg c1 (add_nonneg (add_nonneg p1 p3) p4)
  have d5 := mul_nonneg hq.le (add_nonneg (add_nonneg p1 p2) p4)
  have d6 := mul_nonneg (by positivity : 0 ≤ 88 * β + 8) (add_nonneg (add_nonneg p1 p2) p3)
  rw [b3]
  change _ + 2 * (D * a₁) + _ + _ + _ ≤ _
  linarith only [b2, b4, d1, d2, d3, d4, d5, d6]

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Deficit
end
