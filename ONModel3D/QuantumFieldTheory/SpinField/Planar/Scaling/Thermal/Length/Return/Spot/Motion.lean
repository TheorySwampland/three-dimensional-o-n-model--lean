module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Spot.Rigid
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Spot.Travel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Spot.Uniform.Lift
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Spot.Motion

/-! Cut estimates and uniform bounds for all ordinary magnetic
signs on a selected tail of temperature-dependent rows. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Discrete

open Filter NonGaussian Harmonic QFTInfra.Foundation
open Collision (State UnitFn)
open Collision.Spot (Simple read)
open Harmonic.Spatial (point index)
open FirstZero.Return (Tail)

variable {ι : Type} [Fintype ι] {ν : Path} {z : UnitFn} {t ε : ℝ} {U : Tail}
    {q : ι → Label} {X : ι → Point 2}

/-- A uniform bound for separated magnetic words of a fixed length,
including reflected words with any distribution of signs. -/
theorem separated_on (h : SeparatedBound ν z U) (ht : 0 < t) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ k : ℕ in (U.val : Filter ℕ), ∀ (q : ι → Label), Simple q →
      ∀ x : ι → Site, Scale.Gap x (t * (2:ℝ)^k) →
        0 ≤ read (ν k) z q k x ∧ read (ν k) z q k x ≤ B := by
  obtain ⟨M,hM,hb⟩ := h.apart t ht
  refine ⟨((Fintype.card ι).factorial:ℝ) * (1 + M)^Fintype.card ι,
    mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos _)) (by positivity), ?_⟩
  filter_upwards [hb] with k hk q hq x hx
  refine value_bound (h.free k) (z (Magnetic.mesh k)).property.le hq hM.le ?_
  intro i j hi hj
  have hij : i ≠ j := by
    rintro rfl
    rw [hi] at hj
    contradiction
  apply hk (x i - x j)
  change t ≤ ((2:ℝ)^k)⁻¹ * (‖x i - x j‖ + 1)
  rw [← div_eq_inv_mul, le_div_iff₀ (by positivity), ← dist_eq_norm]
  exact (hx i j hij).trans (le_add_of_nonneg_right zero_le_one)

theorem motion_on (h : SeparatedBound ν z U) (hq : Simple q) : Motion U (fun n => read (ν n) z q n) := by
  intro α f v hv X hi p P _ u hc
  obtain ⟨t, ht, _, hg, hcut⟩ := Spatial.choose hi hc
  obtain ⟨A, hA, ha⟩ := separated_on (ι := {i // P i} ⊕ {i // P i}) h ht
  obtain ⟨B, hB, hb⟩ := separated_on (ι := {i // ¬ P i} ⊕ {i // ¬ P i}) h ht
  have hq₁ := hq.comp (fun i : {i // P i} => i.val)
  have hq₂ := (hq.comp (fun i : {i // ¬ P i} => i.val)).flip
  refine ⟨2 * Real.sqrt (A * B) / t, by positivity, ?_⟩
  intro x hx
  have hpow := (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)).eventually_ge_atTop
    (1 / t)
  filter_upwards [hv.eventually ha, hv.eventually hb, (hv.mono_right U.property).eventually hpow, hx.gap hg,
    hx.cut hcut] with a ha hb hm hx hh m
  let k := v a
  let j := ⌊t * (2:ℝ)^k⌋₊
  let d := ⌊u * (2:ℝ)^k⌋
  have ht₀ := (div_le_iff₀' ht).mp hm
  have hj : (j:ℝ) ≤ t * 2^k := Nat.floor_le (by positivity)
  have hu : t * (2:ℝ)^k ≤ 2*j+1 := by
    have h₀ : t * (2:ℝ)^k < j+1 := Nat.lt_floor_add_one _
    linarith only [h₀, Nat.cast_nonneg (α := ℝ) j]
  have hp (i : {i // P i}) : (d:ℝ) + t * 2^k ≤ p.n.ht (x a i) := by
    have hd : (d:ℝ) ≤ u * 2^k := Int.floor_le _
    linarith only [hd, hh.1 i i.property, ht₀]
  have hn (i : {i // ¬ P i}) : (p.n.ht (x a i):ℝ) + 2*j + t * 2^k ≤ d := by
    have hd : u * (2:ℝ)^k < d+1 := Int.lt_floor_add_one _
    linarith only [hd, hh.2 i i.property, ht₀, hj]
  have he : (fun i : {i // P i} => Word.splitSites p.n P (-(m:ℤ)) (x a) i) =
      fun i : {i // P i} => x a i := by
    funext i
    exact ite_eq_left i.property
  have hf : (fun i : {i // ¬ P i} => Word.splitSites p.n P (-(m:ℤ)) (x a) i) =
      fun i : {i // ¬ P i} => (-(m:ℤ)) • p.n.v + x a i := by
    funext i
    exact ite_eq_right i.property
  rw [Collision.Spot.cut (ν _) z q _ P (x a), Collision.Spot.cut (ν _) z q _ P, he, hf]
  refine (travel (q := fun i : {i // P i} => q i) (s := fun i : {i // ¬ P i} => q i)
    (h.free k) (z (Magnetic.mesh k)).property.le (by positivity) hu
    (Word.restrict_gap hx P) (Word.restrict_gap hx fun i => ¬ P i) hp hn
    (fun w hw => (ha _ (hq₁.sum hq₁.flip) w hw).2)
    (fun w hw => (hb _ (hq₂.sum hq₂.flip) w hw).2) m).trans_eq ?_
  unfold k
  ring

/-- The same bound works for every choice of ordinary magnetic signs. -/
theorem uniform_bound_on (h : SeparatedBound ν z U) (hi : Function.Injective X) :
    ∃ δ B : ℝ, 0 < δ ∧ 0 < B ∧ ∀ᶠ k : ℕ in (U.val : Filter ℕ), ∀ q : ι → Label, Simple q →
      ∀ x : ι → Site, (∀ i, dist (point k (x i)) (X i) ≤ δ) → |read (ν k) z q k x| ≤ B := by
  obtain ⟨δ, t, hδ, ht, hg⟩ := Collision.Spot.uniform_gap hi
  obtain ⟨B, hB, hb⟩ := separated_on (ι := ι) h ht
  refine ⟨δ, B, hδ, hB, ?_⟩
  filter_upwards [hg.filter_mono U.property, hb] with k hk hl q hq x hx
  obtain ⟨h₀, h₁⟩ := hl q hq x (hk x hx)
  exact (abs_of_nonneg h₀).le.trans h₁

theorem uniform_on (h : SeparatedBound ν z U) (hq : Simple q) (hi : Function.Injective X) (he : 0 < ε) :
    ∃ δ B : ℝ, 0 < δ ∧ 0 < B ∧ ∀ᶠ k : ℕ in (U.val : Filter ℕ), ∀ x : ι → Site,
      (∀ i, dist (point k (x i)) (X i) ≤ δ) →
        |read (ν k) z q k x| ≤ B ∧ |read (ν k) z q k x - read (ν k) z q k (index k ∘ X)| ≤ ε := by
  obtain ⟨r, B, hr, hB, hb⟩ := uniform_bound_on h hi
  obtain ⟨s, hs, hu⟩ := Motion.uniform (U := U) (F := fun n => read (ν n) z q n) (motion_on h hq) hi he
  refine ⟨min r s, B, lt_min hr hs, hB, ?_⟩
  filter_upwards [hb, hu] with k hk hl x hx
  exact ⟨hk q hq x (fun i => (hx i).trans (min_le_left _ _)),
    hl x (fun i => (hx i).trans (min_le_right _ _))⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Discrete
