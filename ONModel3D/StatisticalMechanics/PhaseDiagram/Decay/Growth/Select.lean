module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Growth.Profile

/-! The choice of the auxiliary distance, twoplane/envelope.md (2)-(5). Descending
from a small multiple of `d` by factors 256, the first radius with a bounded
ratio of the ordinary axial values is taken. Every step before it gains more
in the ordinary value than it loses in the smoothed amplitude. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Growth

open MeasureTheory

theorem descend {g : ℕ → ℝ} (hg : ∀ r, 0 < g r) (ha : Antitone g) {σ : ℝ} (hσ : 0 ≤ σ) :
    ∃ c : ℝ, 0 < c ∧ ∀ r : ℕ, 64 ≤ r → ∃ t : ℕ, 64 ≤ t ∧ t ≤ r ∧
      g (t / 256) ≤ c * g t ∧ ((r:ℝ) / t) ^ σ * g r ≤ g t := by
  let c := max ((512:ℝ) ^ σ) (g 0 / g (64 * 256))
  have hc : 0 < c := (by positivity : (0:ℝ) < 512 ^ σ).trans_le (le_max_left _ _)
  refine ⟨c,hc,fun r => ?_⟩
  induction r using Nat.strong_induction_on with
  | _ r ih =>
  intro hr
  have hr' : (0:ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  by_cases h : g (r / 256) ≤ c * g r
  · exact ⟨r,hr,le_rfl,h,by rw [div_self hr'.ne',Real.one_rpow,one_mul]⟩
  push Not at h
  have hl : 64 * 256 ≤ r := by
    by_contra hn
    refine absurd h (not_lt.mpr ?_)
    refine (ha (Nat.zero_le _)).trans ?_
    have h₁ : g 0 / g (64 * 256) ≤ c := le_max_right _ _
    rw [div_le_iff₀ (hg _)] at h₁
    exact h₁.trans (mul_le_mul_of_nonneg_left (ha (by omega)) hc.le)
  obtain ⟨t,ht,hu,hd,hi⟩ := ih (r / 256) (by omega) (by omega)
  refine ⟨t,ht,by omega,hd,?_⟩
  have ht' : (0:ℝ) < t := by exact_mod_cast (by omega : 0 < t)
  have hq : (0:ℝ) < (r / 256 : ℕ) := by exact_mod_cast (by omega : 0 < r / 256)
  have hs : (r:ℝ) ≤ 512 * (r / 256 : ℕ) := by exact_mod_cast (by omega : r ≤ 512 * (r / 256))
  have hw : ((r:ℝ) / t) ^ σ ≤ c * (((r / 256 : ℕ) : ℝ) / t) ^ σ := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_left _ _ : (512:ℝ) ^ σ ≤ c)
      (by positivity))
    rw [← Real.mul_rpow (by norm_num) (by positivity),← mul_div_assoc]
    exact Real.rpow_le_rpow (by positivity) (div_le_div_of_nonneg_right hs ht'.le) hσ
  calc ((r:ℝ) / t) ^ σ * g r ≤ c * (((r / 256 : ℕ) : ℝ) / t) ^ σ * g r :=
        mul_le_mul_of_nonneg_right hw (hg r).le
    _ = (((r / 256 : ℕ) : ℝ) / t) ^ σ * (c * g r) := by ring
    _ ≤ (((r / 256 : ℕ) : ℝ) / t) ^ σ * g (r / 256) :=
        mul_le_mul_of_nonneg_left h.le (by positivity)
    _ ≤ g t := hi

variable {N : ℕ+} {i j : Fin N} {ν : ProbabilityMeasure (SpinConfiguration N)} {ρ : ℝ}

/-- An admissible auxiliary distance `r` for the distance `d`. -/
structure Choice (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) (ρ c L C : ℝ)
    (d r : ℕ) : Prop where
  low : 64 ≤ r
  high : 256 * r ≤ d
  ratio : axial i j ν (r / 256) ≤ c * axial i j ν r
  mass : L * axial i j ν (d / 4) ≤ axial i j ν r
  pay : envelope i j ν ρ r * √(axial i j ν (d / 4)) ≤ C * envelope i j ν ρ d * √(axial i j ν r)

/-- The constant of the local ratio does not depend on the required mass `L`. The
last statement is the gain of all the steps before the chosen radius. -/
theorem select (p : Profile i j ν) (q : Reflected i j ν) (hρ : 0 ≤ ρ) {σ : ℝ} (hσ : 2 * ρ ≤ σ) :
    ∃ c : ℝ, 0 < c ∧ ∀ (L : ℝ) (k : ℕ), ∃ (M : ℕ) (C : ℝ), 256 ≤ M ∧ k ≤ M ∧ 0 < C ∧
      ∀ d : ℕ, 64 * M ≤ d →
      ∃ r : ℕ, Choice i j ν ρ c L C d r ∧ r ≤ d / M ∧
        (((d / M : ℕ) : ℝ) / r) ^ σ * axial i j ν (d / M) ≤ axial i j ν r := by
  obtain ⟨c,hc,hs⟩ := descend p.pos p.anti ((mul_nonneg two_pos.le hρ).trans hσ)
  refine ⟨c,hc,fun L k => ?_⟩
  obtain ⟨m,hm,hA⟩ := q.drop (max L 1)
  let M := 256 * (k + 1) * m
  have hMk : 256 * (k + 1) ≤ M := Nat.le_mul_of_pos_right _ hm
  have hMn : 256 ≤ M := by omega
  have hM : (0:ℝ) < M := by exact_mod_cast (by omega : 0 < M)
  refine ⟨M,(2 * (M:ℝ)) ^ ρ,hMn,by omega,by positivity,fun d hd => ?_⟩
  have h64 : 64 ≤ d / M := (Nat.le_div_iff_mul_le (by omega)).mpr hd
  obtain ⟨r,hr,hu,hq,hg⟩ := hs (d / M) h64
  have hMd : M * (d / M) ≤ d := Nat.mul_div_le d M
  have hlt : d < M * (d / M) + M := by
    have := Nat.div_add_mod d M
    have := Nat.mod_lt d (by omega : 0 < M)
    omega
  have hr' : (0:ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  have hle : d / M ≤ d / 4 := Nat.div_le_div_left (by omega) (by norm_num)
  have hg₀ : axial i j ν (d / M) ≤ axial i j ν r := p.anti hu
  have h₁ : max L 1 * axial i j ν (d / 4) ≤ axial i j ν (d / M) := by
    refine le_trans (mul_le_mul_of_nonneg_left (p.anti ?_) (by positivity)) (hA (d / M) (by omega))
    rw [show d / M = d / (256 * (k + 1)) / m from (Nat.div_div_eq_div_mul d _ m).symm]
    exact (Nat.mul_div_le _ m).trans (Nat.div_le_div_left (by omega) (by norm_num))
  have hone : axial i j ν (d / 4) ≤ axial i j ν (d / M) := p.anti hle
  refine ⟨r,⟨hr,?_,hq,?_,?_⟩,hu,hg⟩
  · calc 256 * r ≤ M * (d / M) := Nat.mul_le_mul hMn hu
      _ ≤ d := hMd
  · exact (mul_le_mul_of_nonneg_right (le_max_left _ _) (p.pos _).le).trans (h₁.trans hg₀)
  · have hrd : r ≤ d := hu.trans (Nat.div_le_self _ _)
    have hd' : (0:ℝ) < d := by exact_mod_cast (by omega : 0 < d)
    have hx : 1 ≤ ((d / M : ℕ) : ℝ) / r := by
      rw [one_le_div hr']; exact_mod_cast hu
    have hroot : (((d / M : ℕ) : ℝ) / r) ^ ρ * √(axial i j ν (d / M)) ≤ √(axial i j ν r) := by
      apply Real.le_sqrt_of_sq_le
      rw [mul_pow,Real.sq_sqrt (p.pos _).le,← Real.rpow_natCast,← Real.rpow_mul (by positivity)]
      refine le_trans (mul_le_mul_of_nonneg_right ?_ (p.pos _).le) hg
      exact Real.rpow_le_rpow_of_exponent_le hx (by push_cast; linarith)
    have he : ((d:ℝ) / r) ^ ρ ≤ (2 * (M:ℝ)) ^ ρ * (((d / M : ℕ) : ℝ) / r) ^ ρ := by
      rw [← Real.mul_rpow (by positivity) (by positivity),← mul_div_assoc]
      refine Real.rpow_le_rpow (by positivity) (div_le_div_of_nonneg_right ?_ hr'.le) hρ
      have h2 : d ≤ 2 * M * (d / M) := by
        have : M * 1 ≤ M * (d / M) := Nat.mul_le_mul_left M (by omega)
        rw [Nat.mul_assoc]; omega
      exact_mod_cast h2
    have hB := (p.envelope_pos (ρ := ρ) (by omega : 1 ≤ d)).le
    calc envelope i j ν ρ r * √(axial i j ν (d / 4))
        ≤ (((d:ℝ) / r) ^ ρ * envelope i j ν ρ d) * √(axial i j ν (d / M)) :=
          mul_le_mul (envelope_scale (by omega) hrd) (Real.sqrt_le_sqrt hone)
            (Real.sqrt_nonneg _) (by positivity)
      _ ≤ (((2 * (M:ℝ)) ^ ρ * (((d / M : ℕ) : ℝ) / r) ^ ρ) * envelope i j ν ρ d) *
            √(axial i j ν (d / M)) := by gcongr
      _ = (2 * (M:ℝ)) ^ ρ * envelope i j ν ρ d *
            ((((d / M : ℕ) : ℝ) / r) ^ ρ * √(axial i j ν (d / M))) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hroot (by positivity)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Growth
end
