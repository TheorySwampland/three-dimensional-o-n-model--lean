module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat.Travel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Spot.Uniform

/-! Motion of a separated group in a different heated row at every
dyadic spacing. Uniformity comes from the critical separated upper
bound. The reflection comparison is always in the current row. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat.Component

open Critical Collision Filter NonGaussian Harmonic
open StatisticalMechanics.PhaseDiagram

variable {ι : Type} [Fintype ι] {ν : State} {z : UnitFn} {β : ℕ → ℝ}

theorem motion (h : SeparatedBound ν z)
    (hβ : ∀ᶠ k in atTop, β k ∈ Set.Ioc 0 betaChi) (l : ι → Fin 2) :
    Spot.Motion (fun k => reading (XY.freeState (β k)) (z (Magnetic.mesh k)).val l) := by
  intro α f v hv X hi p P _ u hc
  obtain ⟨t, ht, _, hg, hcut⟩ := Spatial.choose hi hc
  obtain ⟨A, hA, ha⟩ := separated ({i // P i} ⊕ {i // P i}) h ht
  obtain ⟨B, hB, hb⟩ := separated ({i // ¬P i} ⊕ {i // ¬P i}) h ht
  refine ⟨Real.sqrt (A*B) / t, by positivity, ?_⟩
  intro x hx
  have hpow := (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)).eventually_ge_atTop
    (1 / t)
  filter_upwards [hv.eventually ha, hv.eventually hb, hv.eventually hpow, hx.gap hg,
    hx.cut hcut, hv.eventually hβ] with a ha hb hm hx hh hβ' m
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
  have hn (i : {i // ¬P i}) : (p.n.ht (x a i):ℝ) + 2*j + t * 2^k ≤ d := by
    have hd : u * (2:ℝ)^k < d+1 := Int.lt_floor_add_one _
    linarith only [hd, hh.2 i i.property, ht₀, hj]
  have he : (fun i : {i // P i} => Word.splitSites p.n P (-(m:ℤ)) (x a) i) =
      fun i : {i // P i} => x a i := by
    funext i
    exact ite_eq_left i.property
  have hf : (fun i : {i // ¬P i} => Word.splitSites p.n P (-(m:ℤ)) (x a) i) =
      fun i : {i // ¬P i} => (-(m:ℤ)) • p.n.v + x a i := by
    funext i
    exact ite_eq_right i.property
  have hw := Mesh.planar_input hβ'.1 (hβ'.2.trans NonGaussian.Threshold.betaChi_le_critical)
  rw [cut _ _ l P (x a), cut _ _ l P, he, hf]
  refine (travel hw (fun i : {i // P i} => l i) (fun i : {i // ¬P i} => l i)
    (by positivity) hu (Word.restrict_gap hx P) (Word.restrict_gap hx fun i => ¬P i) hp hn
    (ha _ hβ' _) (hb _ hβ' _) m).trans_eq ?_
  unfold k
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat.Component
