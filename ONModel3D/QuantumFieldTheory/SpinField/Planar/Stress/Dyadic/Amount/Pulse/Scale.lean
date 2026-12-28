module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Height.Pulse.Scale

/-! Precision and geometry of the two grids entering the report
comparison. At fixed block multiplier the precision constant is
independent of the number of subcells per reporting distance. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root.Block

open MeasureTheory QFTInfra.Foundation Filter Critical NonGaussian
open StatisticalMechanics.PhaseDiagram
open Height.Minimum

variable {ν : Grid.Law} {C M ε u m ℓ : ℝ}

theorem bounded_of_extension {a : Coefficient}
    (ha : ∀ i, a i ∈ Set.Icc 0 (1 + Height.amplitude)) : Height.Minimum.bounded a :=
  fun i => ⟨(ha i).1,(ha i).2.trans (by linarith only [amplitude_le_one])⟩

theorem fixed_precision (hν : IsFreeBoundaryState betaChi ν) (hm : 100 ≤ m) :
    ∃ M : ℝ, 0 < M ∧ ∀ (N : Nets), N.Comparable →
      ∀ (ω : Nets.Sample) (b : Bool) (w : Point 2) (a : Coefficient),
        Height.Minimum.bounded a → ∀ i : Nets.Label,
        let x := profile N w a
        0 < N.varying ω b x i ∧ precision N ν ω b x i ≤ M / boxSum ν (width ⌊m * N.length b⌋₊) := by
  have hp : 0 < m := by linarith
  have hs := slidingConstant_pos
  have hcap := Band.cap_pos
  refine ⟨Band.cap * (slidingConstant * (3*m)^2),by positivity,?_⟩
  intro N hn ω b w a ha i
  refine ⟨zero_lt_one.trans_le (Band.varying_bounds N ω b w ha i).1,
    (Band.precision_bounds hν hn ω b w ha i).2.trans ?_⟩
  let B := width ⌊m * N.length b⌋₊
  let l := 2 * ⌊N.length b⌋₊
  obtain ⟨hl,h₁,h₂⟩ := Band.radius_ratio hm (N.length_four b)
  have hl' : 0 < (l:ℝ) := Nat.cast_pos.mpr hl
  have hb : l ≤ B := by
    have he := (le_div_iff₀ hl').mp (show 1 ≤ (B:ℝ)/l by linarith only [hm,h₁])
    rw [one_mul] at he
    exact_mod_cast he
  have hb' : 0 < (B:ℝ) := hl'.trans_le (Nat.cast_le.mpr hb)
  have hX := Threshold.boxSum_pos hν B
  have hY := Threshold.boxSum_pos hν l
  have ha' : boxSum ν B ≤ slidingConstant * (3*m)^2 * boxSum ν l := by
    refine ((div_le_iff₀ (sq_pos_of_pos hb')).mp
      (Threshold.boxSum_scale hν hl hb)).trans ?_
    calc
      _ = slidingConstant * ((B:ℝ)/l)^2 * boxSum ν l := by
        field_simp
        exact mul_comm _ _
      _ ≤ _ := by gcongr
  rw [div_le_div_iff₀ hY hX,mul_assoc]
  exact mul_le_mul_of_nonneg_left ha' hcap.le

private theorem cutoff_bounds {B : ℕ} (hu : 0 < u) (hu' : u ≤ 1)
    (hB : 4 ≤ u*B) :
    let t := ⌊u*(B:ℝ)/2⌋₊
    1 ≤ t ∧ t ≤ B ∧ (B:ℝ)/t ≤ 4/u := by
  let t := ⌊u*(B:ℝ)/2⌋₊
  have ht : 1 ≤ t := Nat.le_floor (by push_cast; linarith)
  have ht' : (0:ℝ) < t := Nat.cast_pos.mpr ht
  have hT : (t:ℝ) ≤ u*B/2 := Nat.floor_le (by positivity)
  have hb : (t:ℝ) ≤ B := by
    linarith [mul_le_of_le_one_left (Nat.cast_nonneg B) hu']
  refine ⟨ht,by exact_mod_cast hb,(div_le_div_iff₀ ht' hu).mpr ?_⟩
  rw [mul_comm (B:ℝ)]
  linarith only [hB,Nat.lt_floor_add_one (u*B/2)]

private theorem approximation {k B t : ℕ}
    (hν : IsFreeBoundaryState betaChi ν) (hC : 0 < C) (hM : 0 < M)
    (ht : 1 ≤ t) (hb : t ≤ B) (hr : (B:ℝ)/t ≤ 4/u)
    (hk : C * M * (4/u)^3 / (k:ℝ) ≤ ε) :
    C * (B:ℝ)^3 * M / boxSum ν B * (boxSum ν t / (t:ℝ)^3) * (1 / (k:ℝ)) ≤ ε := by
  have hp := Threshold.boxSum_pos hν B
  have he := Threshold.boxSum_mono hν hb
  have h₁ : 0 < (t:ℝ) := Nat.cast_pos.mpr ht
  calc
    _ ≤ C * (B:ℝ)^3 * M / boxSum ν B * (boxSum ν B / (t:ℝ)^3) * (1 / (k:ℝ)) := by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right he (by positivity))
          (by positivity)) (by positivity)
    _ = C * M * ((B:ℝ)/t)^3 / (k:ℝ) := by
      rw [one_div,← div_eq_mul_inv]
      congr 1
      field_simp
    _ ≤ _ := (show C * M * ((B:ℝ)/t)^3 / (k:ℝ) ≤ C * M * (4/u)^3 / (k:ℝ)
      by gcongr).trans hk

theorem pulse_width (hm : 100 ≤ m) :
    Tendsto (fun ℓ : ℝ => width ⌊m*ℓ⌋₊) atTop atTop := by
  refine tendsto_atTop.mpr fun n => ?_
  filter_upwards [eventually_ge_atTop (4:ℝ),eventually_ge_atTop (n:ℝ)] with ℓ hℓ hn
  exact Nat.cast_le.mp (hn.trans ((le_mul_of_one_le_left (by linarith : 0 ≤ ℓ)
    (by linarith : 1 ≤ m)).trans (Band.block_bounds hm hℓ).1))

theorem pulse_radius (hm : 100 ≤ m) (hu : 0 < u) (hu' : u ≤ 1) :
    ∀ᶠ ℓ : ℝ in atTop,
      let B := width ⌊m*ℓ⌋₊
      4 ≤ u*B ∧ u*(B:ℝ) ≤ B := by
  filter_upwards [(tendsto_natCast_atTop_atTop.comp (pulse_width hm)).eventually_ge_atTop (4/u)]
    with ℓ hl
  exact ⟨(div_le_iff₀' hu).mp hl,mul_le_of_le_one_left (Nat.cast_nonneg _) hu'⟩

theorem pulse_scale (hν : IsFreeBoundaryState betaChi ν) (hm : 100 ≤ m)
    (hC : 0 < C) (hM : 0 < M) (hε : 0 < ε) (hu : 0 < u) (hu' : u ≤ 1) :
    ∀ᶠ k : ℕ in atTop, ∀ᶠ ℓ : ℝ in atTop,
      let B := width ⌊m * ℓ⌋₊
      let t := ⌊u*(B:ℝ)/2⌋₊
      1 ≤ t ∧ t ≤ B ∧
        C * (B:ℝ)^3 * M / boxSum ν B * (boxSum ν t / (t:ℝ)^3) * (1 / (k:ℝ)) ≤ ε ∧
        ∀ N : Nets, N.k = k → N.Comparable → ∀ b, N.length b = ℓ → ∀ q,
          N.length q / N.k ≤ u * B / 256 ∧ 4 * (N.k:ℝ)^2 ≤ N.length q ∧
            N.length q ≤ 3/10 * (B:ℝ) := by
  have hr := (tendsto_const_div_atTop_nhds_zero_nat (C*M*(4/u)^3)).eventually_le_const hε
  filter_upwards [hr,tendsto_natCast_atTop_atTop.eventually_ge_atTop (512/u),
    eventually_gt_atTop 0] with k hk hku hk'
  filter_upwards [eventually_ge_atTop (4:ℝ),eventually_ge_atTop (4/u),
    eventually_ge_atTop (8*(k:ℝ)^2)] with ℓ hℓ hℓu hℓk
  let B := width ⌊m*ℓ⌋₊
  have hb : m*ℓ ≤ B := (Band.block_bounds hm hℓ).1
  have hh : 100 * ℓ ≤ B := (mul_le_mul_of_nonneg_right hm (by linarith : 0 ≤ ℓ)).trans hb
  have ht : 4 ≤ u*B :=
    (div_le_iff₀' hu).mp (hℓu.trans (by linarith : ℓ ≤ B))
  obtain ⟨h₁,h₂,h₃⟩ := cutoff_bounds hu hu' ht
  refine ⟨h₁,h₂,approximation hν hC hM h₁ h₂ h₃ hk,?_⟩
  intro N hn hc b he q
  have hlo := hc b q
  have hup := hc q b
  rw [he] at hlo hup
  rw [hn]
  refine ⟨?_,by linarith only [hℓk,hlo],by linarith only [hup,hh,hℓ]⟩
  rw [div_le_iff₀ (by positivity : (0:ℝ) < k)]
  have hcost := mul_le_mul_of_nonneg_right ((div_le_iff₀' hu).mp hku) (Nat.cast_nonneg B)
  linarith only [hcost,hup,hh,hℓ]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root.Block
end
