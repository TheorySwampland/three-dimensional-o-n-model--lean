module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Filter.Smear.Average
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Filter.Law.Read
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Filter.Trial
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Vanishing curl price on smooth tests implies vanishing strong
plane curl at every sufficiently remote limiting height. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.WallFilter.Smear

open Filter Set Critical NonGaussian QFTInfra.Foundation
open Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Mesh
open QFTInfra.LatticeMaximalCorrelation (shift)
open scoped Topology

variable {ν : Grid.Law} {ρ c s : ℝ} {f : Point 2 → ℝ}

open Displacement (InBox rate stepCost stepCost_pos differences_le central_le)
open Shell (mirror mirror_smul mirror_nonneg)
open Thermal.Exclusion.Detection.Mixing (borel_norm)
open Thermal.Exclusion.Delete.Exterior (time_order)

private theorem scale (hs : 2 ≤ s) :
    0 < ⌊s⌋₊ ∧ s ≤ 2*(⌊s⌋₊:ℝ) ∧ ⌊s⌋₊+⌊s⌋₊ ≤ ⌊16*s⌋₊ ∧ ⌊16*s⌋₊ ≤ 32*⌊s⌋₊ := by
  have hp : 1 ≤ ⌊s⌋₊ := Nat.le_floor (by norm_num; linarith only [hs])
  have hp' : (1:ℝ) ≤ ⌊s⌋₊ := by exact_mod_cast hp
  have hb : s ≤ 2*(⌊s⌋₊:ℝ) := by linarith only [hp',Nat.lt_floor_add_one s]
  refine ⟨hp,hb,Nat.le_floor ?_,?_⟩
  · push_cast
    linarith only [hs,Nat.floor_le (show 0 ≤ s by linarith)]
  have he : (⌊16*s⌋₊:ℝ) ≤ 32*(⌊s⌋₊:ℝ) :=
    (Nat.floor_le (by linarith : 0 ≤ 16*s)).trans (by linarith only [hb])
  exact_mod_cast he

private theorem curl_bound (hν : IsFreeBoundaryState betaChi ν) (ht : Current.BoundedTwist) :
    ∃ A > (0:ℝ), ∀ s : ℝ, 2 ≤ s → ∀ V, Trial ν s V → ∀ i j, Reading ν s (curl s V i j) ∧
      ∀ n : ℕ, 11*⌊s⌋₊ ≤ n → mirror ν (curl s V i j) n ≤ A := by
  obtain ⟨C,hC,hc⟩ := Shell.mirror_bound_of_twist hν ht
  have hstep := stepCost_pos
  refine ⟨2*stepCost*C + 2*stepCost*C,by positivity,fun s hs V hV i j => ?_⟩
  have hs' : 0 < s := by linarith
  have hr (i j) : Reading ν s (grad s (V j) i) :=
    ((hV.reading j).grad hν (half_pos hs').le s i).mono (by linarith)
  refine ⟨(hr i j).sub (hr j i),fun n hn => ?_⟩
  obtain ⟨hp,hb,_⟩ := scale hs
  have hm (i j) : mirror ν (grad s (V j) i) n ≤ 2*stepCost*C := by
    have hx := ((hV.reading j).mono (half_le_self hs'.le)).inBox
    have hu := hc _ hp _ hx.measurable hx.memLp hx.dependsOn (9*⌊s⌋₊) (by omega)
    have hw := hu.trans (mul_le_mul_of_nonneg_left
      ((prediction_le_m s V j).trans_eq hV.unit) hC.le)
    rw [mul_one] at hw
    have hv := (central_le hν hx (by omega : ⌊s⌋₊ < n) i).trans
      (differences_le hν hx [i] (h := 9*⌊s⌋₊) (by omega) hp (by norm_num; omega))
    rw [List.length_singleton,pow_one] at hv
    rw [grad,mirror_smul,abs_of_pos hs']
    refine (mul_le_mul hb (hv.trans (mul_le_mul_of_nonneg_left hw (by positivity)))
      (mirror_nonneg ..) (by positivity)).trans_eq ?_
    field_simp
  exact (Displacement.sub_le hν ((hr i j).inBox.enlarge (by omega : ⌊s⌋₊ ≤ n))
    ((hr j i).inBox.enlarge (by omega))).trans (add_le_add (hm i j) (hm j i))

theorem curl_zero (hν : IsFreeBoundaryState betaChi ν) (ht : Current.BoundedTwist)
    {u : Filter ℕ} {R e : ℕ → ℝ} {V : ℕ → Fin 3 → Observable}
    (hs : Tendsto R u atTop) (he : Tendsto e u (𝓝 0))
    (h : ∀ᶠ n in u, Trial ν (R n) (V n) ∧ Curled (R n) (V n) (e n)) :
    CurlZero u (fun n => ⌊R n⌋₊) R V := by
  obtain ⟨D,hD,hd⟩ := Shell.mirror_bound_of_twist hν ht
  obtain ⟨A,_,ha⟩ := curl_bound hν ht
  have hn := tendsto_nat_floor_atTop.comp hs
  intro i j
  filter_upwards [eventually_gt_atTop 256] with t ht' q hq
  have hu : Tendsto (fun n => ((256*⌊R n⌋₊ : ℕ):ℝ)/⌊R n⌋₊) u (𝓝 256) := by
    simpa only [Nat.cast_mul,Nat.cast_ofNat,mul_div_assoc,mul_one,Function.comp_apply] using
      (Shift.self_ratio hn).const_mul 256
  have hfar := (time_order hn hu hq ht').1
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have hr : Tendsto (fun ρ : ℝ => 3*rate*ρ*A) (𝓝[>] 0) (𝓝 0) := by
    have h₀ : Tendsto (fun ρ : ℝ => ρ) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    simpa only [mul_zero,zero_mul] using (h₀.const_mul (3*rate)).mul_const A
  obtain ⟨ρ,⟨hρ,h₁⟩,hρε⟩ := (Eventually.and
    (show ∀ᶠ r : ℝ in 𝓝[>] 0, r ∈ Ioo 0 1 from Ioo_mem_nhdsGT one_pos)
    (hr.eventually_lt_const hε)).exists
  obtain ⟨f,hf,c,hc,hf'⟩ := exists_window hρ h₁
  have hl := ((he.const_mul D).div_const c).add_const (3*rate*ρ*A)
  rw [mul_zero,zero_div,zero_add] at hl
  filter_upwards [h,hs.eventually_ge_atTop 2,hfar,hl.eventually_lt_const hρε] with n hv hs' hn' he'
  obtain ⟨hp,_,hlo,hhi⟩ := scale hs'
  obtain ⟨hx,hb⟩ := ha _ hs' _ hv.1 i j
  have hy := (inside hν hx.inBox f).enlarge hlo
  have hw := hd _ (by omega : 0 < ⌊16*R n⌋₊) _ hy.measurable hy.memLp hy.dependsOn (q n)
    (by omega)
  have hz := hw.trans (mul_le_mul_of_nonneg_left (hv.2 f hf i j) hD.le)
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (norm_nonneg _),borel_norm hx.bounded hx.support
    (by omega),← StatisticalMechanics.free_unique hν NonGaussian.Threshold.free_at_chi]
  refine ((hf' _ (by linarith : 0 < R n)).control hν hx.inBox (by linarith) (by omega)
    hρ h₁ hc (hb _ (by omega))).trans_lt ?_
  exact lt_of_le_of_lt (add_le_add (div_le_div_of_nonneg_right hz hc.le) le_rfl) he'

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.WallFilter.Smear
end
