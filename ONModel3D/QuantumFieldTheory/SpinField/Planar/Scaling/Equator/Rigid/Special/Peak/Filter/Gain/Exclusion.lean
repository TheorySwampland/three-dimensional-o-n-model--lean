module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Filter.Exclusion
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Filter.Gain.Odd
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A first nonzero radial coefficient survives the plane map.
Strictly faster decay at distant mirrors therefore excludes every layer
through degree two for an invariant polar reading. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.WallFilter

open Filter Set Stress.Fixed
open Equator.Peak.Wall
open Equator.Peak.Wall.Width (output)
open Selection.Threshold (Fiber)
open Thermal.Exclusion.Detection.Mixing (Priced factor_mono borel_norm)
open Thermal.Exclusion.Detection.Positive.Cross (Frame)
open Thermal.Dose.Transport.Physical (Heats unitRadial)
open Thermal.Dose.Transport.Physical renaming radial → evolve
open UniqueCFT.Geometry.Wedge (Motion Flow Translation)
open UniqueCFT.Entropy.PulseWord.Algebra (Conjugation)
open NonGaussian (betaChi)
open Thermal.Exclusion.Delete.Exterior (time_order radius_limit System)
open scoped Topology

variable {u : Ultrafilter ℕ} {P : Fiber} {C : Frame P (u : Filter ℕ)}
    {N q : ℕ → ℕ} {X Y : ℕ → Observable} {R : ℕ → ℝ} {a t U A : ℝ}
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {J : Conjugation H} {l : Flow (Motion H)} {p : ℝ → H →L[ℂ] H}
    {j : P.E →ₗᵢ[ℝ] H} {x y : H} {ν : Stress.Fixed.Construction.Mesh.Grid.Law}

variable [CompleteSpace H] {Θ : Conjugation H}
local notation "T" => unitRadial J l p
local notation "N₀" => fun i => ⌊R i⌋₊

namespace Gain

private theorem vanish {d B e : ℝ} (hh : Heats J l p) (hs : Levels T) (hd : d < e)
    (hx : ∀ᶠ r : ℝ in 𝓝[>] 0, ‖J.push (p 1) (evolve J l p r x)‖ ≤ B * r^e) :
    part T d x = 0 := by
  classical
  by_contra hv
  have hf : {c | c ≤ d ∧ part T c x ≠ 0}.Finite := by
    refine (hs.finite d).subset ?_
    rintro c ⟨hc,hc'⟩
    exact ⟨hc,(Submodule.ne_bot_iff _).mpr ⟨_,part_mem _ _ _,hc'⟩⟩
  have hn : hf.toFinset.Nonempty := ⟨d,hf.mem_toFinset.mpr ⟨le_rfl,hv⟩⟩
  let b := hf.toFinset.min' hn
  obtain ⟨hb,hb'⟩ : b ≤ d ∧ part T b x ≠ 0 := hf.mem_toFinset.mp (Finset.min'_mem _ _)
  let z := part T b x
  have hz : z ∈ layer T b := part_mem _ _ _
  have hzero (c : ℝ) (hc : c ≤ b) : part T c (x-z) = 0 := by
    rw [map_sub]
    rcases hc.eq_or_lt with h|h
    · rw [h,part_self hz]
      exact sub_self _
    have hw : part T c x = 0 := by
      by_contra hf'
      exact h.not_ge (Finset.min'_le _ c (hf.mem_toFinset.mpr ⟨h.le.trans hb,hf'⟩))
    rw [hw,part_other hs.symmetric hz h.ne,sub_zero]
  obtain ⟨q,hq,hgap⟩ := hs.gap b
  have ht (a : ℝ) (ha : b < a) : Tendsto (fun r : ℝ => r^(a-b)) (𝓝[>] 0) (𝓝 0) := by
    have h : Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    simpa only [Real.zero_rpow (sub_pos.mpr ha).ne'] using
      h.rpow_const (p := a-b) (Or.inr (sub_pos.mpr ha).le)
  have hl := ((ht e (hb.trans_lt hd)).const_mul B).add ((ht q hq).mul_const ‖x-z‖)
  rw [mul_zero,zero_mul,zero_add] at hl
  apply hb'
  apply Width.output_injective hh 1
  have h : ‖J.push (p 1) z‖ ≤ 0 := by
    refine ge_of_tendsto hl ?_
    filter_upwards [hx,Ioo_mem_nhdsGT zero_lt_one] with r hr hr'
    have hr₁ : r ∈ Ioc (0:ℝ) 1 := ⟨hr'.1,hr'.2.le⟩
    have hrem := (Width.output_le hh 1 _).trans (radial_decay hh hs hgap hzero hr₁)
    rw [output,(l _).norm_map] at hrem
    apply (mul_le_mul_iff_right₀ (Real.rpow_pos_of_pos hr'.1 b)).mp
    calc
      _ = ‖J.push (p 1) (evolve J l p r z)‖ := by
        rw [layer_power hh hz hr₁,ContinuousLinearMap.map_smul_of_tower,norm_smul,
          Real.norm_of_nonneg (Real.rpow_nonneg hr'.1.le _)]
      _ ≤ B*r^e + r^q*‖x-z‖ := by
        conv_lhs => rw [show z = x-(x-z) by abel,map_sub,map_sub]
        exact (norm_sub_le ..).trans (add_le_add hr hrem)
      _ = _ := by
        rw [mul_add,mul_left_comm (r^b) B,← mul_assoc (r^b) (r^(q-b)),
          ← Real.rpow_add hr'.1,← Real.rpow_add hr'.1,
          show b+(e-b) = e by ring,show b+(q-b) = q by ring]
  rw [output,output,map_zero,show J.push (p 1) (part T b x) = 0 from norm_le_zero_iff.mp h]

end Gain

theorem excludes (hν : IsFreeBoundaryState betaChi ν) (ht : Current.BoundedTwist)
    (hs : Tendsto R u atTop) (hh : Heats J l p) (hl : Levels T) (ha : 16 ≤ a) :
    Excludes ν C R j J l p a := by
  obtain ⟨e,he,B,hB,k,_,hg⟩ := Gain.strict hν ht
  intro V hv v hrep i d hd
  have hN : Tendsto N₀ u atTop := tendsto_nat_floor_atTop.comp hs
  have ha' : 0 < a := by linarith only [ha]
  have hprice := trial_priced hs hv i
  have h₁ : Tendsto (fun n => ((k*⌊R n⌋₊:ℕ):ℝ)/⌊R n⌋₊) u (𝓝 (k:ℝ)) := by
    simpa only [Nat.cast_mul,mul_div_assoc,mul_one] using (Shift.self_ratio hN).const_mul (k:ℝ)
  have hbound (t : ℝ) (hat : a ≤ t) (hkt : (k:ℝ) < t) :
      ‖J.push (p 1) (evolve J l p (a/t) (v i))‖ ≤ B*(1/t)^e := by
    have ht' := ha'.trans_le hat
    have hq := radius_limit hN ht'
    have hm := (hrep i).mirror hν hN (hprice.mono fun _ h => ⟨h.1,h.2.1⟩)
      (by linarith only [ha,hat]) hat hq
    rw [output,(l _).norm_map] at hm
    have hp := (((tendsto_const_nhds (x := (1:ℝ))).div hq ht'.ne').rpow_const
      (p := e) (Or.inl (one_div_pos.mpr ht').ne')).const_mul B
    refine le_of_tendsto_of_tendsto hm hp ?_
    filter_upwards [hv,hprice,hN.eventually hg,(time_order hN h₁ hq hkt).1] with n hn hp' hg' hq'
    have hX : Construction.Displacement.Odd.Test ⌊R n⌋₊ (V n i) :=
      ⟨hp'.1,hp'.2.1,fun O _ => hn.polar.invariant i O,
        by simpa only [Construction.Displacement.Odd.Parity.full_point] using hn.polar.odd i⟩
    refine (hg' _ hX _ hq'.le).trans ?_
    rw [Pi.div_apply,one_div,inv_div]
    exact mul_le_of_le_one_right (by positivity) hp'.2.2
  refine Gain.vanish (B := B*(1/a)^e) hh hl (hd.trans_lt he) ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one,
    Ioo_mem_nhdsGT (show (0:ℝ) < a/(k+1) by positivity)] with r hr hr'
  have ht' := (div_le_div_of_nonneg_left ha'.le hr.1 hr.2.le)
  rw [div_one] at ht'
  have hk : (k:ℝ) < a/r := by
    refine (lt_add_one _).trans ?_
    rw [lt_div_iff₀ hr.1,mul_comm,← lt_div_iff₀ (by positivity)]
    exact hr'.2
  have hy := hbound (a/r) ht' hk
  rw [show a/(a/r) = r by field_simp,show 1/(a/r) = (1/a)*r by field_simp,
    Real.mul_rpow (by positivity) hr.1.le,← mul_assoc] at hy
  exact hy

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.WallFilter
end
