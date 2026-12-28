module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat.DoseCompare
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Continuity

/-! Exact thermal dilation by squeezing at nearby spatial multipliers.
All field limits used in the identification have fixed positive dose. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat

open Critical Collision Filter NonGaussian
open QFTInfra.Foundation (Point)
open Critical.Interaction (radius)
open Reheat (profile kernel)
open scoped Topology

variable {ν : State} {S : LatticeFamily} {p : RealTest} {u w : ℕ → ℕ}
    {t s Δ e : ℝ} {P Q V : FieldLaw 2} {X : Point 2}

theorem Consistent.dilation (hf : Consistent ν S p Q)
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (hT : Tendsto (Unit.T ν) atTop atTop)
    (hr : Bond.Recovers ν hS p) (hd : Bond.Detected Q Δ e)
    (ht : 0 < t) (h : HeatedLimit ν S p (Unit.T ν) t u Q P)
    (hz : Tendsto (fun i => rate betaChi (Unit.T ν) m (u i) t) atTop (𝓝 0))
    (hs : 0 < s) (k : HeatedLimit ν S p (Unit.T ν) (t*s^(3-e)) w Q V)
    (hX : X ≠ 0) :
    kernel V X = s^(2*Δ) * profile P (s * radius X) := by
  have he : 0 < 3-e := by
    have hh := (hd.interval hν hS h.critical).2.2.2.trans_le (min_le_right _ _)
    linarith
  have hc := Reheat.profile_continuousAt hν hS hp h hT ht.le (mul_pos hs (radius_pos hX))
  have hm : Tendsto (fun r : ℝ => r^(2*Δ) * profile P (r * radius X))
      (𝓝 s) (𝓝 (s^(2*Δ) * profile P (s * radius X))) :=
    (Real.continuousAt_rpow_const s (2*Δ) (.inl hs.ne')).tendsto.mul
      (hc.tendsto.comp (tendsto_id.mul_const (radius X)))
  have ho := fun {r : ℝ} (hr' : 0 < r) =>
    hf.compare (q := t*s^(3-e)) hν hS hp hT hr hd ht h hz (by positivity) k hX hr'
  apply le_antisymm
  · refine ge_of_tendsto (hm.mono_left (nhdsWithin_le_nhds (s := Set.Iio s))) ?_
    filter_upwards [Ioo_mem_nhdsLT hs] with r hr'
    exact (ho hr'.1).1 (mul_lt_mul_of_pos_left (Real.rpow_lt_rpow hr'.1.le hr'.2 he) ht)
  · refine le_of_tendsto (hm.mono_left (nhdsWithin_le_nhds (s := Set.Ioi s))) ?_
    filter_upwards [self_mem_nhdsWithin] with r hr'
    have hsr : s < r := hr'
    exact (ho (hs.trans hsr)).2 (mul_lt_mul_of_pos_left (Real.rpow_lt_rpow hs.le hsr he) ht)

/-- A single family for the entire one-sided budget, with the true
thermal exponent and the original magnetic unit. -/
theorem Consistent.scaled_family (hf : Consistent ν S p Q)
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (hT : Tendsto (Unit.T ν) atTop atTop)
    (hr : Bond.Recovers ν hS p) (hd : Bond.Detected Q Δ e)
    (ht : 0 < t) (h : HeatedLimit ν S p (Unit.T ν) t u Q P)
    (hz : Tendsto (fun i => rate betaChi (Unit.T ν) m (u i) t) atTop (𝓝 0)) :
    ∃ U : ℝ → FieldLaw 2, U 0 = P ∧
      (∀ w ≥ (0:ℝ), HeatedLimit ν S p (Unit.T ν) (t+w) u Q (U w)) ∧
      ∀ x ≥ (0:ℝ), ∀ X : Point 2, X ≠ 0 → kernel (U (increment t (3-e) x)) X =
        (1+x)^(2*Δ) * profile P ((1+x) * radius X) := by
  obtain ⟨U,hU,hk⟩ := hf.family hν hS hp hT ht h
  refine ⟨U,hU,hk,fun x hx X hX => ?_⟩
  have hs := le_add_of_nonneg_right (a := (1:ℝ)) hx
  have he : 0 < 3-e := by
    have hh := (hd.interval hν hS h.critical).2.2.2.trans_le (min_le_right _ _)
    linarith
  have hw : 0 ≤ increment t (3-e) x :=
    mul_nonneg ht.le (sub_nonneg.mpr (Real.one_le_rpow hs he.le))
  have hv := hk _ hw
  rw [show t + increment t (3-e) x = t * (1+x)^(3-e) by unfold increment; ring] at hv
  exact hf.dilation (s := 1+x) hν hS hp hT hr hd ht h hz (by positivity) hv hX

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat
