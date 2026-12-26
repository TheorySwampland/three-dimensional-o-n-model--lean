module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Spot.Motion.Bound
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Spot.Motion.Travel

/-! A uniform translation estimate for any group below a strict cut.
The gap is chosen in physical coordinates, so its cost is independent
of the lattice representatives along the filter. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Spot

open NonGaussian Harmonic Filter

variable {ι : Type} [Fintype ι] {ν : State} {z : UnitFn} {Δ : ℝ} {q : ι → Label}

private theorem cut (ν : State) (z : UnitFn) (q : ι → Label) (v : ℕ)
    (P : ι → Prop) [DecidablePred P] (x : ι → Site) :
    read ν z q v x =
      value ν (z (Magnetic.mesh v)).val
        (Sum.elim (fun i : {i // P i} => q i) (fun i : {i // ¬ P i} => q i))
        (Sum.elim (fun i => x i) (fun i => x i)) := by
  rw [read, value, value, Word.use_cut ν _ q P x, Fintype.card_congr (Equiv.sumCompl P)]

theorem motion_on (h : SeparatedBound ν z) (hq : Simple q) : Motion (read ν z q) := by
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
  filter_upwards [hv.eventually ha, hv.eventually hb, hv.eventually hpow, hx.gap hg,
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
  rw [cut ν z q _ P (x a), cut ν z q _ P, he, hf]
  refine (Motion.travel (q := fun i : {i // P i} => q i) (s := fun i : {i // ¬ P i} => q i)
    h.free (z (Magnetic.mesh k)).property.le (by positivity) hu
    (Word.restrict_gap hx P) (Word.restrict_gap hx fun i => ¬ P i) hp hn
    (fun w hw => (ha _ (hq₁.sum hq₁.flip) w hw).2)
    (fun w hw => (hb _ (hq₂.sum hq₂.flip) w hw).2) m).trans_eq ?_
  unfold k
  ring

theorem motion (h : Regular ν z Δ) (hq : Simple q) : Motion (read ν z q) :=
  motion_on h.separated hq

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Spot
