module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Local.Path
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Panel.Threshold
import ONModel3D.QuantumFieldTheory.SpinField.Critical.PointDecay

/-! At comparable lattice separations the free dipole is uniformly
comparable with the squared level of the original thermal row. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Local

open Critical Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Stress Stress.Fixed
open Detect (Row)
open NonGaussian (betaChi)
open NonGaussian.Bridge.Arm (readCharge)
open Length.Weak (level level_pos level_sq)
open Heat (cosine)
open Truncate (Strong high high_nonneg)
open scoped Topology

variable {ν : Collision.State} {S : LatticeFamily} {p : RealTest} {hS : IsRawField S}

namespace Sequence

variable {s : Sequence ν} {δ ε : ℝ} {K : ℕ}

def L (s : Sequence ν) (i : ℕ) := level (s.β i) (s.n i)

def pair (s : Sequence ν) (i : ℕ) (x y : Site) := readCharge (s.law i) (dipole x y)

def ratio (s : Sequence ν) (i : ℕ) (x y : Site) :=
  s.l i (cosine (dipole x y)) / s.pair i x y

theorem rows (s : Sequence ν) (b : Insertion.Base ν S hS p) :
    ∀ᶠ i in atTop, Row (s.β i) (s.law i) := by
  filter_upwards [s.late.eventually (Insertion.eventual_row b.free b.nonzero b.recovers 1)]
    with i hi
  exact hi _ ⟨zero_le_one,le_rfl⟩

theorem L_pos {i : ℕ} (hr : Row (s.β i) (s.law i)) : 0 < s.L i :=
  level_pos (Length.in_band hr.band) (s.pos i)

theorem level_bound {β : ℝ} {r R : ℕ} (hb : β ∈ Set.Ioc 0 betaChi)
    (hr : 0 < r) (hR : r ≤ R) :
    level β r ^ 2 ≤ ((R:ℝ)/r)^3 * level β R ^ 2 := by
  have hn : (0:ℝ) < R := Nat.cast_pos.mpr (hr.trans_le hR)
  rw [level_sq hb,level_sq hb,div_pow,div_mul_div_cancel₀' (pow_ne_zero 3 hn.ne')]
  exact div_le_div_of_nonneg_right (Length.mono hb hR) (by positivity)

theorem lower_pair (b : Insertion.Base ν S hS p) (hs : s.Bounds) (hK : 1 ≤ K) :
    ∃ c > (0:ℝ), ∀ᶠ i in atTop, ∀ x ∈ box (K*s.n i), ∀ y ∈ box (K*s.n i),
      c * s.L i ^ 2 ≤ s.pair i x y := by
  obtain ⟨d,_,c,hc,h⟩ := Panel.lower_bound
  have hK' : (0:ℝ) < K := Nat.cast_pos.mpr hK
  refine ⟨c/(K:ℝ)^3,by positivity,?_⟩
  have h₁ := hs.mass.const_mul (K:ℝ)
  rw [mul_zero] at h₁
  filter_upwards [s.rows b,s.late.eventually_ge_atTop d,h₁.eventually_le_const zero_lt_one]
    with i hi hd hm x hx y hy
  have hn := s.pos i
  have hr : s.n i ≤ K*s.n i := Nat.le_mul_of_pos_left _ hK
  have hb := Length.in_band hi.band
  have hp := level_pos hb (hn.trans_le hr)
  have hm' : ((K*s.n i:ℕ):ℝ)*m (s.β i) ≤ 1 := by
    rw [Nat.cast_mul,mul_assoc]
    exact hm
  have hl := h _ _ hi _ (hd.trans hr) hm' (⟨x,hx⟩,⟨y,hy⟩)
  rw [Panel.normalized,pow_one,le_div_iff₀ (sq_pos_of_pos hp)] at hl
  have hu := level_bound hb hn hr
  rw [Nat.cast_mul,mul_div_cancel_right₀ _ (Nat.cast_pos.mpr hn : (0:ℝ) < s.n i).ne'] at hu
  refine (mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ c / (K:ℝ)^3)).trans ?_
  rw [← mul_assoc,div_mul_cancel₀ _ (by positivity : (K:ℝ)^3 ≠ 0)]
  exact hl

theorem gap_upper {β : ℝ} {μ : Collision.State} {x y : Site} {r : ℕ}
    (hr : Row β μ) (hr' : 0 < r) (hg : (r:ℝ) ≤ ‖x-y‖) :
    readCharge μ (dipole x y) ≤ pointDecayConstant * level β r ^ 2 := by
  have hb := Length.in_band hr.band
  have h := Length.Return.Active.of_mem hb
  rw [hr.state,level_sq hb]
  refine (h.corr_dipole x y).le.trans ?_
  rw [← mul_div_assoc]
  exact spinTwoPoint_decay h.regular.reflection h.regular.symmetric h.regular.nonneg hr'
    (by rwa [dist_zero_right])

theorem upper_pair (s : Sequence ν) (b : Insertion.Base ν S hS p) (hδ : 0 < δ) :
    ∃ C > (0:ℝ), ∀ᶠ i in atTop, ∀ x y : Site, δ * s.n i ≤ ‖x-y‖ →
      s.pair i x y ≤ C * s.L i ^ 2 := by
  let t := min δ 1
  have ht : 0 < t := by unfold t; positivity
  have hp := pointDecayConstant_pos
  refine ⟨pointDecayConstant*(2/t)^3,by positivity,?_⟩
  have hh := ((tendsto_natCast_atTop_atTop (R := ℝ)).comp s.late).const_mul_atTop ht
  filter_upwards [s.rows b,hh.eventually_ge_atTop 2] with i hi hlarge x y hxy
  let r := ⌊t*s.n i⌋₊
  change 2 ≤ t*(s.n i:ℝ) at hlarge
  have h₁ : (r:ℝ) ≤ t*s.n i := Nat.floor_le (by positivity)
  have h₂ : t*s.n i < (r:ℝ)+1 := Nat.lt_floor_add_one _
  have hr : (0:ℝ) < r := by linarith only [h₂,hlarge]
  have h₀ := h₁.trans (mul_le_of_le_one_left (Nat.cast_nonneg _) (min_le_right δ 1))
  have hg := h₁.trans ((mul_le_mul_of_nonneg_right (min_le_left δ 1) (Nat.cast_nonneg _)).trans hxy)
  have ht' : (s.n i:ℝ)/r ≤ 2/t := (div_le_div_iff₀ hr ht).mpr (by linarith only [h₂,hlarge])
  have hc := (level_bound (Length.in_band hi.band) (Nat.cast_pos.mp hr) (Nat.cast_le.mp h₀)).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) ht' 3) (sq_nonneg _))
  rw [mul_assoc]
  exact (gap_upper hi (Nat.cast_pos.mp hr) hg).trans (mul_le_mul_of_nonneg_left hc hp.le)

end Sequence
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Local
end
