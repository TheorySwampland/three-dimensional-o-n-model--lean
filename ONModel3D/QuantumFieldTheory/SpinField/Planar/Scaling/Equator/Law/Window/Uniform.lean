module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Law.Window.Cover
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Law.Window.Rare
import Mathlib.Order.Filter.AtTopBot.Archimedean

/-! Uniform zero density at arbitrary continuous or discrete starting
times. A sample at an exceptional time occupies a disjoint interval of
one step in the enlarged exceptional set. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Law.Window

open Filter Set
open scoped Topology

variable {X : Type} [TopologicalSpace X] [T2Space X]
  {Y : ℝ → X} {K : Set X} {A : Set ℝ} {S : ℝ → X → X}
  {m δ D : X → ℝ} {r s ε : ℝ}

theorem enlarge_enlarge (A : Set ℝ) (s r : ℝ) :
    enlarge (enlarge A s) r ⊆ enlarge A (s + r) := by
  rintro t ⟨u, ⟨v, hv, h₁⟩, h₂⟩
  exact ⟨v, hv, (abs_sub_le v u t).trans (add_le_add h₁ h₂)⟩

theorem exceptional_length (h : Evolution K S m δ) (hk : IsCompact K)
    (a : Axis K S δ D r) (ht : Trajectory Y K)
    (hs : ∀ {t : ℕ → ℝ} {P : X}, Tendsto t atTop atTop → Tendsto (Y ∘ t) atTop (𝓝 P) →
      ∀ u, Tendsto (fun j => Y (t j + u)) atTop (𝓝 (S u P)))
    (d : Peak.Gauge (fixed K S)) (ha : Avoids Y (fixed K S) (enlarge A r))
    (he : 0 < ε) (t₀ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ≥ t₀, ∀ T ≥ 0, length A t T ≤ ε * T + C := by
  obtain ⟨C, hc, hC⟩ := exceptional_count h hk a ht hs d ha he t₀
  have hr := a.pos
  refine ⟨(ε + C) * r, by positivity, fun t htt T hT => ?_⟩
  refine (length_le_count A hr t T).trans
    ((mul_le_mul_of_nonneg_right (hC t htt _) hr.le).trans ?_)
  have hf := (le_div_iff₀ hr).mp (Nat.floor_le (div_nonneg hT hr.le))
  rw [Nat.cast_add, Nat.cast_one]
  linarith only [mul_le_mul_of_nonneg_left hf he.le]

theorem uniform_length (h : Evolution K S m δ) (hk : IsCompact K)
    (a : Axis K S δ D r) (ht : Trajectory Y K)
    (hs : ∀ {t : ℕ → ℝ} {P : X}, Tendsto t atTop atTop → Tendsto (Y ∘ t) atTop (𝓝 P) →
      ∀ u, Tendsto (fun j => Y (t j + u)) atTop (𝓝 (S u P)))
    (d : Peak.Gauge (fixed K S)) (ha : Avoids Y (fixed K S) (enlarge A r))
    (he : 0 < ε) (t₀ : ℝ) :
    ∀ᶠ T in atTop, ∀ t ≥ t₀, length A t T / T < ε := by
  obtain ⟨C, _, hC⟩ := exceptional_length h hk a ht hs d ha (half_pos he) t₀
  filter_upwards [eventually_gt_atTop (C / (ε / 2)), eventually_gt_atTop 0] with T hT hp
  intro t htt
  apply (div_lt_iff₀ hp).mpr
  linarith only [hC t htt T hp.le, (div_lt_iff₀ (half_pos he)).mp hT]

theorem uniform_count (h : Evolution K S m δ) (hk : IsCompact K)
    (a : Axis K S δ D r) (ht : Trajectory Y K)
    (hs : ∀ {t : ℕ → ℝ} {P : X}, Tendsto t atTop atTop → Tendsto (Y ∘ t) atTop (𝓝 P) →
      ∀ u, Tendsto (fun j => Y (t j + u)) atTop (𝓝 (S u P)))
    (d : Peak.Gauge (fixed K S)) (hp : 0 < s)
    (ha : Avoids Y (fixed K S) (enlarge A (s + r))) (he : 0 < ε) (t₀ : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∀ t ≥ t₀, count A s t n / n < ε := by
  have hv : Avoids Y (fixed K S) (enlarge (enlarge A s) r) := by
    intro t P hP htt hY
    exact (ha hP htt hY).mono fun j hj hx => hj (enlarge_enlarge A s r hx)
  have hl := uniform_length h hk a ht hs d hv he t₀
  have hlim : Tendsto (fun n : ℕ => (n : ℝ) * s) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_mul_const hp
  filter_upwards [hlim.eventually hl, eventually_gt_atTop 0] with n hn hn'
  intro t htt
  have h₀ : 0 < (n : ℝ) := Nat.cast_pos.mpr hn'
  have h₁ := (div_lt_iff₀ (mul_pos h₀ hp)).mp (hn t htt)
  apply (div_lt_iff₀ h₀).mpr
  apply lt_of_mul_lt_mul_right _ hp.le
  rw [mul_assoc]
  exact (count_le_length A hp t n).trans_lt h₁

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Law.Window
