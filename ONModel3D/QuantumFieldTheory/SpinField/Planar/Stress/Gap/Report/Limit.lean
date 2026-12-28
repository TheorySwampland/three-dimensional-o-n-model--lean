module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Report.Signal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Report.Far
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Report.Near
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Gradient

/-!
# The vacuum consequence of the matching hypothesis

First fix the report accuracy, then send the mesh to zero. The
support wall has radius `t`, the annulus starts at `64*t`, and the
last vacuum reading lies inside the far observed shell.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Report

open Critical NonGaussian MeasureTheory ProbabilityTheory Filter
open scoped Topology InnerProductSpace

variable {A s m : ℕ} {π : ProbabilityMeasure (Pattern 2 (annulus A s))}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {noise : ProbabilityMeasure ℝ}
    {a : Fin m → Site → SpinSpace 2} {C D : ℝ}

open Construction StatisticalMechanics
variable {t L : ℕ} {X H : Observable}

variable {n : ℕ → ℕ} {V : PointSource n} {u v p : ℝ}

def unit (ν : ProbabilityMeasure (SpinConfiguration 2)) (s : ℕ) : ℝ :=
  Real.sqrt ((s : ℝ) ^ 3 * boxSum ν s)

/-- Uniform absence of response in each fixed-size table, with the
coefficient scale and the additive noise of the specified experiment. -/
def QuietReports (ν : ProbabilityMeasure (SpinConfiguration 2)) (V : PointSource n) : Prop :=
  ∀ A : ℕ, 128 ≤ A → ∀ noise : ProbabilityMeasure ℝ, noise.toMeasure ≪ volume →
    ∀ (m : ℕ) (C : ℝ), 0 < C → ∀ v : ℝ, 0 < v → ∀ d : ℝ, 0 < d →
      ∀ᶠ k in atTop, let s := 64 * ⌊v * n k⌋₊
        ∀ a : Fin m → Site → SpinSpace 2, (∀ i x, ‖a i x‖ ≤ C / unit ν s) →
          ∀ w, Test w 1 → |pairing ν (V.X k) (average A s noise a w)| ≤ d

theorem radii (hn : Tendsto n atTop atTop) (hA : 1 ≤ A) (hu : 0 < u) :
    let v := u / (96 * A)
    ∀ᶠ k in atTop, let s := 64 * ⌊v * n k⌋₊
      A * s < ⌊u * n k⌋₊ ∧ ⌊u * n k⌋₊ ≤ 2 * (A * s) := by
  let v : ℝ := u / (96 * A)
  have hp : 0 < (A : ℝ) := Nat.cast_pos.mpr hA
  have hv : 0 < v := by unfold v; positivity
  have h₁ : Tendsto (fun j => (⌊u * n j⌋₊ : ℝ) / n j) atTop (𝓝 u) :=
    (tendsto_nat_floor_mul_div_atTop hu.le).comp (tendsto_natCast_atTop_atTop.comp hn)
  have h₂ : Tendsto (fun j => (⌊v * n j⌋₊ : ℝ) / n j) atTop (𝓝 v) :=
    (tendsto_nat_floor_mul_div_atTop hv.le).comp (tendsto_natCast_atTop_atTop.comp hn)
  have h₃ := (h₂.const_mul 64).const_mul (A : ℝ)
  have hl : (A : ℝ) * (64 * v) < u := by unfold v; field_simp; linarith
  have hr : u < 2 * ((A : ℝ) * (64 * v)) := by unfold v; field_simp; linarith
  filter_upwards [hn.eventually (eventually_gt_atTop 0), h₃.eventually_lt h₁ hl,
    h₁.eventually_lt (h₃.const_mul 2) hr] with k hk hkl hkr
  have hnk : 0 < (n k : ℝ) := Nat.cast_pos.mpr hk
  rw [← mul_div_assoc, ← mul_div_assoc, div_lt_div_iff_of_pos_right hnk] at hkl
  rw [← mul_div_assoc, ← mul_div_assoc, ← mul_div_assoc,
    div_lt_div_iff_of_pos_right hnk] at hkr
  change A * (64 * ⌊v * n k⌋₊) < ⌊u * n k⌋₊ ∧ ⌊u * n k⌋₊ ≤ 2 * (A * (64 * ⌊v * n k⌋₊))
  exact_mod_cast And.intro hkl hkr.le

private theorem vacuum_small (hν : IsFreeBoundaryState betaChi ν)
    (hz : QuietReports ν V) (hn : Tendsto n atTop atTop)
    (hA : 128 ≤ A) (hN : noise.toMeasure ≪ volume)
    {F : ℕ → ℝ} {M : ℕ → ℕ} {b : ∀ j : ℕ, ℕ → Fin (M j) → Site → SpinSpace 2}
    (hb : ∀ j, 0 < F j ∧ ∀ s : ℕ, 1 ≤ s → ∀ i x, ‖b j s i x‖ ≤ F j / unit ν s)
    (hm : ∀ ε : ℝ, 0 < ε → ∀ᶠ j : ℕ in atTop, ∀ᶠ s : ℕ in atTop,
      ∃ π : ProbabilityMeasure (Pattern 2 (annulus A s)),
        IsAnnulusLaw A s π ∧ matchingError A s π noise (b j s) < ε)
    (hc : 0 < C) (hd : 0 < D)
    (hi : ∀ᶠ t : ℕ in atTop, ∀ A : ℕ, 1 ≤ A → InnerBound A (64*t) t C)
    (ho : ∀ s : ℕ, 5 ≤ s → OuterBound ν s D)
    (hu : 0 < u) (hv : 0 < v) (he : v = u / (96 * A))
    {B : ℝ} (hB : 0 < B) (hp : ∀ᶠ k in atTop, prediction (V.X k) ⌊v * n k⌋₊ ≤ B) :
    Tendsto (fun k => vacuum ν (V.X k) ⌊u * n k⌋₊) atTop (𝓝 0) := by
  let Z := 4 * (C * B * D)
  have hZ : 0 < Z := by unfold Z; positivity
  refine Metric.tendsto_nhds.mpr fun e he' => ?_
  obtain ⟨j, hj⟩ := (hm (e / 2 / Z) (by positivity)).exists
  have hr := radii hn (by omega : 1 ≤ A) hu
  dsimp only at hr
  rw [← he] at hr
  have ht := fraction_grows hn hv
  have hs : Tendsto (fun k => 64 * ⌊v * n k⌋₊) atTop atTop :=
    tendsto_atTop_mono (fun k => Nat.le_mul_of_pos_left _ (by decide)) ht
  have ha := hz A hA noise hN (M j) (F j) (hb j).1 v hv (e/2) (half_pos he')
  filter_upwards [hp, ht.eventually hi, ht.eventually (eventually_gt_atTop 0),
    V.support_fraction hv, hr, hs.eventually hj, ha] with k hk hki hkt hks hkr hjk hak
  let t := ⌊v * n k⌋₊
  let s := 64 * t
  have h₁ : 1 ≤ A := by omega
  have h₂ : 5 ≤ s := by unfold s t; omega
  obtain ⟨π, hπ, herror⟩ := hjk
  obtain ⟨w, hw, h⟩ := vacuum_estimate hν hπ h₁ hkt
    (show t ≤ s by unfold s; omega) hkr.1 hkr.2 hc.le hd.le (hki A h₁)
    (ho _ (le_trans h₂ (Nat.le_mul_of_pos_left _ h₁))) (V.bounded k)
    (dependsOn_box_mono hks (V.support k)) noise (b j s)
  have he₁ := hak _ ((hb j).2 s (by omega)) w hw
  have he₂ : 4 * (C * prediction (V.X k) t * D) ≤ Z := by
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hk hc.le) hd.le) (by norm_num)
  have htail : 4 * (C * prediction (V.X k) t * D) * matchingError A s π noise (b j s) < e / 2 := by
    have hnn : 0 ≤ 4 * (C * prediction (V.X k) t * D) :=
      mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg hc.le (prediction_nonneg _ _)) hd.le)
    rcases lt_or_eq_of_le hnn with hpos | hzero
    · exact (mul_lt_mul_of_pos_left herror hpos).trans_le
        ((mul_le_mul_of_nonneg_right he₂ (by positivity)).trans_eq (mul_div_cancel₀ _ hZ.ne'))
    · rw [← hzero, zero_mul]
      exact half_pos he'
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (vacuum_nonneg ..)]
  exact h.trans_lt ((add_lt_add_of_le_of_lt he₁ htail).trans_eq (add_halves e))

theorem QuietReports.silent (hz : QuietReports ν V)
    (hν : IsFreeBoundaryState betaChi ν) (ht : Current.BoundedTwist) (hm : Matched ν)
    (hn : Tendsto n atTop atTop) (hp : V.Degree p) : V.Silent ν := by
  obtain ⟨A, noise, M, F, b, hA, hN, hb, hmatch⟩ := hm
  obtain ⟨C, hc, hi⟩ := near_control ht
  obtain ⟨D, hd, ho⟩ := outer_control hν ht
  obtain ⟨E, hE, hg⟩ := hp
  have ha : 0 < (A : ℝ) := Nat.cast_pos.mpr (by omega)
  have hv : Tendsto (fun u : ℝ => u / (96 * A)) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · simpa only [zero_div] using!
        (show Tendsto (fun u : ℝ => u) (𝓝[>] 0) (𝓝 0) from nhdsWithin_le_nhds).div_const
          (96 * A)
    · filter_upwards [self_mem_nhdsWithin] with u hu
      exact div_pos hu (by positivity)
  filter_upwards [self_mem_nhdsWithin, hv.eventually hg] with u hu h
  have hv' : 0 < u / (96 * A) := div_pos hu (by positivity)
  exact vacuum_small hν hz hn hA hN (M := M) (b := b) (F := F) hb hmatch hc hd hi ho hu hv'
    rfl (mul_pos hE (Real.rpow_pos_of_pos hv' _)) h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Report
end
