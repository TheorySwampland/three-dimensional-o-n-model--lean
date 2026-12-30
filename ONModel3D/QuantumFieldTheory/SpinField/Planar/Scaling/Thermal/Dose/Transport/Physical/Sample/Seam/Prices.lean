module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Sample.Seam.Exchange
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Sample.Tilt.Geometry
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result
import Mathlib.Tactic.Linarith

/-! A cap estimate gives domination on a single side of either
source. The same price radius also leaves enough clearance for the
slab between the two sources. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Sample.Seam

open Filter MeasureTheory StatisticalMechanics
open NonGaussian (betaChi)
open Thermal.Exclusion.Wall (vacuum Pair)
open Thermal.Exclusion.Wall.Separation (fieldMeasure)
open Thermal.Exclusion.Wall.Separation.Patch (Valid Spin Reading Dominates)
open Thermal.Exclusion.Wall.Separation.Patch.Density.Retreat
open Stress.Fixed.Shell.Slide (Local lower upper ratioCost)
open scoped Topology Classical

variable {ι : Type} {l : Filter ι} {P : ι → Pair} {D : ι → Set Site}
    {N r n : ι → ℕ} {a b c d e : ι → ℤ} {x y : ι → Site} {B : ℝ} {q : ℕ}

open Thermal.Exclusion (sites mem_sites)
open Sample.Tilt (endSite cut Priced)
open Stress.Fixed.Shell.Slide (ratioCost_pos)

variable {E : ι → Finset Site} {t z s : ℝ}

local notation "m₀" => 32 + ratioCost * 2

theorem Paid.cap (hp : Paid l P r B x y) (hb : 0 < B) (hr : Tendsto r l atTop)
    (hgap : ∀ᶠ i in l, x i 2 + 16*r i < y i 2)
    (hE : ∀ᶠ i in l, Cap (r i) (x i) (y i) (E i)) :
    Controlled l P (fun i => E i) := by
  obtain ⟨C,hC,hp'⟩ := Thermal.Exclusion.Wall.Separation.Patch.Density.Retreat.price Current.bounded_twist 2 hb
  intro ε hε
  refine ⟨ε^2/C,by positivity,?_⟩
  filter_upwards [hp,hgap,hE,hr.eventually hp'] with i hi hg he hc X hx hs hδ
  have hh := he.bound (i := 2) hi.1 hi.2 hc hC.le hg X hx hs
  have hm : (∫ σ, X σ ∂(fieldMeasure (P i)).toMeasure) =
      ∫ σ, (P i).source σ * X σ ∂vacuum := by
    change (∫ σ, X σ ∂vacuum.withDensity (fun σ => ENNReal.ofReal ((P i).source σ))) = _
    rw [integral_withDensity_eq_integral_toReal_smul (P i).source_measurable.ennreal_ofReal
      (.of_forall fun _ => ENNReal.ofReal_lt_top)]
    exact integral_congr_ae (.of_forall fun σ => by
      simp only [ENNReal.toReal_ofReal ((P i).source_nonneg σ),smul_eq_mul])
  rw [hm]
  apply lt_of_pow_lt_pow_left₀ 2 hε.le
  exact hh.trans_lt ((lt_div_iff₀' hC).mp hδ)

theorem choose_radius (ht : 0 < t) :
    ∃ s : ℝ, 0 < s ∧ s ≤ 1 ∧ ((m₀ : ℕ):ℝ)*s ≤ t/4 := by
  have hm : 0 < ((m₀:ℕ):ℝ) := by positivity
  exact ⟨min 1 (t/4 / ((m₀:ℕ):ℝ)),by positivity,min_le_left ..,
    (le_div_iff₀' hm).mp (min_le_right ..)⟩

private theorem cut_add {k m : ℕ} {u : ℝ} (hs : 0 < s) (ht : 0 ≤ t)
    (hz : t + k*s ≤ u) :
    cut t m + k*cut s m ≤ cut u m := by
  have h : ⌊t*m⌋₊ + k*⌊s*m⌋₊ ≤ ⌊u*m⌋₊ := by
    apply Nat.le_floor
    push_cast
    refine (add_le_add (Nat.floor_le (by positivity))
      (mul_le_mul_of_nonneg_left (Nat.floor_le (by positivity)) (Nat.cast_nonneg _))).trans ?_
    rw [← mul_assoc,← add_mul]
    exact mul_le_mul_of_nonneg_right hz (Nat.cast_nonneg _)
  unfold cut
  exact_mod_cast h

theorem margins (ht : 0 < t) (hz : 40*t < z) (hs : 0 < s)
    (hm : ((m₀:ℕ):ℝ)*s ≤ t/4) (m : ℕ) :
    let r := ⌊s*m⌋₊
    let w := (ratioCost * (2*r) : ℕ)
    32*(r:ℤ) + w ≤ cut (t/4) m ∧ cut (t/4) m ≤ cut (2*t) m ∧
      cut (2*t) m + w + 32*r ≤ cut z m := by
  have h₁ := cut_add (k := m₀) (m := m) hs (le_refl (0:ℝ)) ((zero_add _).trans_le hm)
  have h₂ := cut_add (k := m₀) (m := m) hs (by positivity : 0 ≤ 2*t)
    (u := z) (by linarith)
  rw [show cut 0 m = 0 by simp [cut],zero_add] at h₁
  dsimp only
  refine ⟨?_,Tilt.cut_mono (by linarith) _,?_⟩
  · convert h₁ using 1
    unfold cut
    push_cast
    ring
  convert h₂ using 1
  unfold cut
  push_cast
  ring

theorem room (ht : 0 < t) (hs : 0 < s) :
    ∃ q : ℕ, ∀ m : ℕ, 0 < ⌊s*m⌋₊ → cut (2*t) m + 32*cut s m ≤ (q*⌊s*m⌋₊:ℕ) := by
  let k := ⌈4*t/s⌉₊
  have hk : 4*t ≤ (k:ℝ)*s := (div_le_iff₀ hs).mp (Nat.le_ceil _)
  refine ⟨k+32,fun m hm => ?_⟩
  have hr : 1 ≤ (⌊s*m⌋₊:ℝ) := by exact_mod_cast hm
  have hw : s*m ≤ 2*(⌊s*m⌋₊:ℝ) := by linarith only [hr,Nat.lt_floor_add_one (s*m)]
  have hh : ⌊2*t*m⌋₊ ≤ k*⌊s*m⌋₊ := by
    apply Nat.cast_le (α := ℝ) |>.mp
    rw [Nat.cast_mul]
    refine (Nat.floor_le (by positivity : 0 ≤ 2*t*m)).trans ?_
    linarith only [mul_le_mul_of_nonneg_right hk (Nat.cast_nonneg (α := ℝ) m),
      mul_le_mul_of_nonneg_left hw (Nat.cast_nonneg (α := ℝ) k)]
  rw [add_mul]
  unfold cut
  exact_mod_cast add_le_add_left hh (32*⌊s*m⌋₊)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Sample.Seam
end
