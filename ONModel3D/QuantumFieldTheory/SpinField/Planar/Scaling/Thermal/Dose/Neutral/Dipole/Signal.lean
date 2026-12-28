module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Neutral.Dipole.Power

/-! The two annular readings of the centered dipole determine
a unique dyadic ratio, and the normalized readings converge
at every fixed positive radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Neutral.Dipole

open Critical QFTInfra.Foundation QFTInfra.CFT Filter MeasureTheory Stress
open Critical.Interaction hiding radius
open Stress.Insertion.Radial
open Stress.Geometry
open Crossing (Spectrum)
open Crossing.Mobius (point point_injective frame)
open scoped Topology InnerProductSpace

variable {K : Kernel 2} {Δ t : ℝ} {Q : FieldLaw 2} {μ : Spectrum}

open Leg (Magnetic Geometry)
open Sphere.Power (Leading)
open NonGaussian.Pairing (WordBound)

variable {d : ℝ} {x : Magnetic K Δ}

open Bond.Singlet

variable {k s : ℝ} (r : Bond.Radial Q Δ μ) (h : Geometry r.K Δ)
    {y : Magnetic r.K Δ} (hp : Profile r.K Δ d y)

def amplitude (K : Kernel 2) (Δ d : ℝ) (y : Magnetic K Δ) :=
  Real.sqrt ((4:ℝ)^d * ⟪base K Δ,y⟫_ℝ)

theorem Profile.amplitude_pos (h : Profile K Δ d x) : 0 < amplitude K Δ d x :=
  Real.sqrt_pos.mpr (mul_pos (by positivity) (Leading.positive h))

include h hp

theorem Profile.signal (hs : 0 < s) :
    Tendsto (fun t => normalized r.K Δ t s) (𝓝[>] 0)
      (𝓝 (amplitude r.K Δ d y * s^d)) := by
  have h₀ : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have ht : Tendsto (fun t : ℝ => t*s) (𝓝[>] 0) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨by simpa only [zero_mul] using h₀.mul_const s,
      (eventually_mem_set.mpr self_mem_nhdsWithin).mono fun _ he => mul_pos he hs⟩
  have ho : Tendsto (fun t : ℝ => t^2) (𝓝[>] 0) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨by simpa using h₀.pow 2,
      (eventually_mem_set.mpr self_mem_nhdsWithin).mono fun _ he => sq_pos_of_pos he⟩
  have ha := hp.read r h
  have hb := ((ha.comp ht).div (ha.comp ho).sqrt hp.amplitude_pos.ne').mul_const (s^d)
  rw [Real.div_sqrt] at hb
  refine hb.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  change 0 < t at ht
  have ht' := Real.rpow_pos_of_pos ht d
  have hs' := Real.rpow_pos_of_pos hs d
  simp only [Function.comp_apply,Pi.div_apply,normalized]
  rw [Real.sqrt_div' _ (Real.rpow_pos_of_pos (sq_pos_of_pos ht) _).le,
    Real.mul_rpow ht.le hs.le,show (t^2)^d = (t^d)^2 by rw [sq,sq,Real.mul_rpow ht.le ht.le],
    Real.sqrt_sq ht'.le]
  rw [div_div_eq_mul_div,div_mul_eq_mul_div,
    mul_assoc (Bond.Singlet.read r.K Δ (t*s) / _),div_mul_cancel₀ _ (mul_pos ht' hs').ne']

theorem Profile.test_iff : Test r.K Δ k ↔ k = (1/2:ℝ)^d := by
  let c := amplitude r.K Δ d y * (1/2:ℝ)^d
  have hc : 0 < c := mul_pos hp.amplitude_pos (by positivity)
  have ha := hp.signal r h (by norm_num : (0:ℝ) < 1/2)
  have hb := hp.signal r h (by norm_num : (0:ℝ) < 1/4)
  have he : (1/4:ℝ)^d = (1/2:ℝ)^d * (1/2:ℝ)^d := by
    rw [← Real.mul_rpow (by norm_num) (by norm_num)]
    norm_num
  have hm := (hb.sub (ha.mul_const k)).abs
  rw [he,← mul_assoc,← mul_sub] at hm
  constructor
  · rintro ⟨_,_,ht⟩
    by_contra hn
    have hh : 0 < |c * ((1/2:ℝ)^d - k)| := abs_pos.mpr
      (mul_ne_zero hc.ne' (sub_ne_zero.mpr (Ne.symm hn)))
    obtain ⟨δ,hδ,hg⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
      (hm.eventually_const_lt (half_lt_self hh))
    obtain ⟨t,ht,ht',_,hbad⟩ := ht _ (lt_min hδ (half_pos hh))
    exact ((lt_min_iff.mp hbad).2).not_ge (le_of_lt (hg (a := t) ⟨ht,(lt_min_iff.mp ht').1⟩))
  rintro rfl
  rw [sub_self,mul_zero,abs_zero] at hm
  refine ⟨c/2,half_pos hc,fun ε hε => ?_⟩
  obtain ⟨t,ht,hl,hu⟩ := ((eventually_mem_set.mpr (Ioo_mem_nhdsGT hε)).and
    ((ha.eventually_const_lt (half_lt_self hc)).and (hm.eventually_lt_const hε))).exists
  exact ⟨t,ht.1,ht.2,hl.le,hu⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Neutral.Dipole
end
