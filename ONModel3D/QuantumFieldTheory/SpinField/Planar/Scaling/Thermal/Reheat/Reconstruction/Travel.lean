module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Reconstruction.Axis
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat.Moving
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Rotation.Point.Variation

/-! A dyadic displacement bound with a different temperature and
a different positive multiplier at every index. The second moment
bound for the current row suffices for all finite words. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Reconstruction

open Critical Collision Filter NonGaussian Harmonic Pairing StatisticalMechanics.PhaseDiagram
open Heat.Component (reading reading_le cut travel)
open Length (Band input in_band)
open scoped Topology

variable {ι : Type} [Fintype ι] {b : ℕ → Band} {w : ℕ → ℝ}

def Separated (b : ℕ → Band) (w : ℕ → ℝ) : Prop :=
  (∀ k, 0 ≤ w k) ∧ ∀ t : ℝ, 0 < t → ∃ C > (0 : ℝ), ∀ᶠ k in atTop,
    ∀ y : Site, t * 2^k ≤ ‖y‖ → w k ^ 2 * spinTwoPoint (XY.freeState (b k)) y ≤ C

theorem reading_bound (ι : Type) [Fintype ι] (h : Separated b w) {t : ℝ} (ht : 0 < t) :
    ∃ B > (0 : ℝ), ∀ᶠ k : ℕ in atTop,
      ∀ (l : ι → Fin 2) (x : ι → Site), Scale.Gap x (t * 2^k) →
      reading (XY.freeState (b k)) (w k) l x ≤ B := by
  let _ : LinearOrder ι := LinearOrder.lift' _ (Fintype.equivFin ι).injective
  obtain ⟨C, hc, hb⟩ := h.2 t ht
  let D := pairSum (fun _ _ : ι => C) Finset.univ
  refine ⟨|D| + 1, by positivity, ?_⟩
  filter_upwards [hb] with k hk l x hx
  refine le_trans (reading_le (in_band (b k).property) (h.1 k) hc.le l x ?_)
    ((le_abs_self D).trans (le_add_of_nonneg_right zero_le_one))
  intro i j hij
  exact hk _ (by rw [← dist_eq_norm]; exact hx j i hij.symm)

theorem motion (h : Separated b w) (l : ι → Fin 2) :
    Spot.Motion (fun k => reading (XY.freeState (b k)) (w k) l) := by
  intro α f v hv X hi p P _ u hc
  obtain ⟨t, ht, _, hg, hcut⟩ := Spatial.choose hi hc
  obtain ⟨A, hA, ha⟩ := reading_bound ({i // P i} ⊕ {i // P i}) h ht
  obtain ⟨B, hB, hb⟩ := reading_bound ({i // ¬P i} ⊕ {i // ¬P i}) h ht
  refine ⟨Real.sqrt (A*B) / t, by positivity, ?_⟩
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
  have hw := input (b k)
  rw [cut _ _ l P (x a), cut _ _ l P, he, hf]
  refine (travel hw (fun i : {i // P i} => l i) (fun i : {i // ¬P i} => l i)
    (by positivity) hu (Word.restrict_gap hx P) (Word.restrict_gap hx fun i => ¬P i) hp hn
    (ha _) (hb _) m).trans_eq ?_
  unfold k
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Reconstruction
