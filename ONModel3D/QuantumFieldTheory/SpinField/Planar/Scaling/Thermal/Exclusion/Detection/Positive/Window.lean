module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Mixing.Grid
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior.Bounds
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shell.Cross
import Mathlib.Tactic.FieldSimp

/-! One-mirror control of a positive finite-width preparation, followed
by the full-wall estimate at a larger physical radius. Only finitely
many fixed doubling distances are used at each fixed width. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive

open Filter MeasureTheory StatisticalMechanics PhaseDiagram
open Stress.Fixed (prediction IsBoundedObservable)
open Stress.Fixed.Shell (mirror mirror_nonneg Transfers)
open NonGaussian (betaChi)
open Wall (Observable)
open Mixing (factor distance factor_pos cast_distance distance_le)
open scoped Topology

open NonGaussian.Threshold (free_at_chi)
open Stress.Fixed.Construction.Displacement (mirror_antitone)

variable {ι : Type*} {l : Filter ι} {N : ι → ℕ} {a s d C : ℝ}
  {X : ι → Observable} {n r L K : ℕ}

/-- Half-width of the inserting square and the initial support radius. -/
def size (a : ℝ) (n : ℕ) := ⌈2*a*n⌉₊
def radius (a : ℝ) (n : ℕ) := 2 * size a n

/-- The preparation is recorded before the factor `a ^ (-d)` is applied. -/
structure Window (l : Filter ι) (N : ι → ℕ) (X : ι → Observable) (a d C : ℝ) : Prop where
  localize : ∀ᶠ i in l, DependsOn (X i) (box (radius a (N i)) : Set Site) ∧
    prediction (X i) (radius a (N i)) ≤ C
  decay : ∀ k : ℕ, ∀ᶠ i in l, (factor k)^d *
    mirror (XY.freeState betaChi) (X i) (distance (radius a (N i)) k) ≤ C

private theorem uniform {Y : Observable} (hd : 0 ≤ d) (hL : L ≤ K*r)
    (hx : DependsOn Y (box r : Set Site))
    (h : ∀ k ≤ K, (factor k)^d * mirror (XY.freeState betaChi) Y (distance r k) ≤ C)
    (j : ℕ) (hj : 2*r ≤ j) (hl : j ≤ L) :
    (j:ℝ)^d * mirror (XY.freeState betaChi) Y j ≤ (r:ℝ)^d * (2^d * C) := by
  obtain ⟨k,hk,hu,hv⟩ := Mixing.bracket hj (Mixing.to_grid (hl.trans hL))
  have h₁ : (j:ℝ) ≤ 2 * (factor k * r) := by
    rw [← cast_distance]
    exact_mod_cast hv
  have h₂ := mirror_antitone free_at_chi (Mixing.inside Y hx)
    ((show r ≤ 2*r by omega).trans (distance_le r k)) hu
  have hp := factor_pos k
  refine (mul_le_mul (Real.rpow_le_rpow (by positivity) h₁ hd) h₂
    (mirror_nonneg ..) (by positivity)).trans ?_
  rw [Real.mul_rpow (by positivity) (by positivity),
    Real.mul_rpow hp.le (Nat.cast_nonneg _)]
  exact le_trans (le_of_eq (by ring))
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (h k hk) (by positivity))
      (by positivity))

private theorem geometry (ha : 0 < a) (hs : 16*a ≤ s) (hn : 1 ≤ a*n) :
    let r := radius a n
    let L := ⌊s*n⌋₊
    2*r ≤ L ∧ L ≤ ⌈s/a⌉₊ * r ∧ (r : ℝ) ≤ (12 * a / s) * L := by
  intro r L
  have hs' : 0 < s := by linarith
  have hm := Nat.le_ceil (2*a*n)
  have hh := Nat.ceil_lt_add_one (show 0 ≤ 2*a*n by positivity)
  have h₀ : 4*a*n ≤ r := by
    rw [show r = 2 * ⌈2*a*n⌉₊ from rfl, Nat.cast_mul, Nat.cast_ofNat]
    linarith only [hm]
  have h₁ : (r : ℝ) ≤ 6*a*n := by
    rw [show r = 2 * ⌈2*a*n⌉₊ from rfl, Nat.cast_mul, Nat.cast_ofNat]
    linarith only [hh,hn]
  have h₂ : s*n ≤ 2*(L:ℝ) := by
    have h := Nat.lt_floor_add_one (s*n)
    change s*n < (L:ℝ)+1 at h
    linarith only [h,mul_le_mul_of_nonneg_right hs (Nat.cast_nonneg (α := ℝ) n),hn]
  refine ⟨?_,?_,?_⟩
  · refine (Nat.le_floor_iff (by positivity : 0 ≤ s*n)).mpr ?_
    rw [Nat.cast_mul,Nat.cast_ofNat]
    linarith only [h₁,mul_le_mul_of_nonneg_right hs (Nat.cast_nonneg (α := ℝ) n),hn]
  · apply Nat.cast_le (α := ℝ) |>.mp
    rw [Nat.cast_mul]
    refine (Nat.floor_le (by positivity : 0 ≤ s*n)).trans ?_
    have h₃ := (div_le_iff₀ ha).mp (Nat.le_ceil (s/a))
    exact (mul_le_mul_of_nonneg_right h₃ (Nat.cast_nonneg n)).trans (by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (by linarith only [h₀,hn]) (by positivity))
  · rw [div_mul_eq_mul_div, le_div_iff₀ hs']
    linarith only [mul_le_mul_of_nonneg_right h₁ hs'.le,
      mul_le_mul_of_nonneg_left h₂ ha.le]

theorem size_large (ha : 0 < a) (hn : Tendsto N l atTop) :
    Tendsto (fun i => size a (N i)) l atTop := by
  refine tendsto_atTop.2 fun b => ?_
  have h := (tendsto_natCast_atTop_atTop.comp hn).const_mul_atTop
    (by positivity : 0 < 2*a)
  filter_upwards [h.eventually_ge_atTop (b : ℝ)] with i hi
  exact Nat.cast_le.mp (hi.trans (Nat.le_ceil _))

theorem radius_large (ha : 0 < a) (hn : Tendsto N l atTop) :
    Tendsto (fun i => radius a (N i)) l atTop :=
  tendsto_atTop_mono (fun i => Nat.le_mul_of_pos_left _ (by decide : 0 < 2))
    (size_large ha hn)

theorem full (ht : Current.BoundedTwist) (hd : 0 ≤ d) (hC : 0 < C) :
    ∃ E > (0:ℝ), ∀ {a s : ℝ} {X : ι → Observable}, 0 < a → 16*a ≤ s → Tendsto N l atTop →
      Window l N X a d C → ∀ᶠ i in l,
        DependsOn (X i) (box ⌊s*N i⌋₊ : Set Site) ∧
        prediction (X i) ⌊s*N i⌋₊ ≤ E * (a/s)^d := by
  obtain ⟨D,hD,h⟩ := Stress.Fixed.Shell.transfers free_at_chi ht hd
  refine ⟨D * (C + 2^d*C) * (12:ℝ)^d,by positivity,?_⟩
  intro a s X ha hs hn hx
  have hs' : 0 < s := by linarith
  have h₀ := ((tendsto_natCast_atTop_atTop.comp hn).const_mul_atTop ha).eventually_ge_atTop 1
  filter_upwards [h₀, (radius_large ha hn).eventually h, hx.localize,
    (eventually_all_finite (Set.finite_Iic ⌈s/a⌉₊)).mpr (fun k _ => hx.decay k)]
    with i hN htr hx hg
  let r := radius a (N i)
  let L := ⌊s*N i⌋₊
  obtain ⟨hl,hu,hr⟩ := geometry ha hs (n := N i) hN
  have hbound := htr L hl _ (IsBoundedObservable.of_continuous (X i).continuous) hx.1
    ((r : ℝ)^d * (2^d * C)) (by positivity) (uniform hd hu hx.1 hg)
  have hp : (0:ℝ) < L := by
    have hL : 1 ≤ L := (Nat.le_floor_iff (by positivity : 0 ≤ s*N i)).mpr
      (by rw [Nat.cast_one]
          change 1 ≤ a * N i at hN
          linarith only [hN,mul_le_mul_of_nonneg_right hs (Nat.cast_nonneg (α := ℝ) (N i))])
    exact Nat.cast_pos.mpr hL
  refine ⟨hx.1.mono (Finset.coe_subset.mpr (Critical.Cut.box_subset
    (show r ≤ L by omega))),?_⟩
  refine le_of_mul_le_mul_left ?_ (Real.rpow_pos_of_pos hp d)
  have hr' : (r:ℝ)^d ≤ (12 * a / s * L)^d := Real.rpow_le_rpow (by positivity) hr hd
  calc
    _ ≤ D * ((r : ℝ)^d*C + (r:ℝ)^d*(2^d*C)) :=
      hbound.trans (mul_le_mul_of_nonneg_left
        (add_le_add (mul_le_mul_of_nonneg_left hx.2 (by positivity)) le_rfl) hD.le)
    _ = D * (C + 2^d*C) * (r:ℝ)^d := by ring
    _ ≤ D * (C + 2^d*C) * (12 * a / s * L)^d :=
      mul_le_mul_of_nonneg_left hr' (by positivity)
    _ = _ := by
      rw [mul_div_assoc,Real.mul_rpow (by positivity) hp.le,
        Real.mul_rpow (by norm_num : (0:ℝ) ≤ 12) (by positivity)]
      ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive
end
