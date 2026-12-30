module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Filter.Average.Project
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Filter.Decay
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! To transport decay through cubic averaging, first use the full wall
at every large fixed multiplier. The averaged wall prices control all
later mirrors with the same power. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.WallFilter.Average

open Filter Critical NonGaussian
open Stress (direction)
open Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Mesh
open Root (CubeAction prediction_internalAverage_le)
open QFTInfra.Lattice.MaximalCorrelation (signedPermutation)
open QFTInfra.LatticeMaximalCorrelation (shift)
open Displacement (step)

variable {ν : Grid.Law} {s t U : ℝ} {X Y : Observable} {V W : Fin 3 → Observable} {n : ℕ}

open Roll (Fee)
open Shell (mirror mirror_nonneg)
open MeasureTheory Set
open scoped Topology

private theorem read_gradient (hν : IsFreeBoundaryState betaChi ν)
    (hx : Fee s U X) (hs : 2 ≤ s) (i : Fin 3) : Reading ν s (grad s X i) := by
  refine ⟨grad_bounded hx.bounded _ _,hx.gradient_box hs _,?_⟩
  have hi (z : Site) : Integrable (shift z X) ν.toMeasure := (hx.bounded.translate z).integrable ν
  simp only [grad_apply,Pi.smul_apply,smul_eq_mul,Pi.sub_apply,integral_const_mul,
    integral_sub (hi _) (hi _),Displacement.shift_mean hν hx.bounded.1,sub_self,mul_zero]

private theorem difference (hν : IsFreeBoundaryState betaChi ν)
    (hV : Trial ν s V) (hX : Fee s U X) (hs : 2 ≤ s) :
    (∀ i, Reading ν s ((V-grad s X) i)) ∧ m s (V-grad s X) ≤ 1+4*U := by
  have hg := read_gradient hν hX hs
  refine ⟨fun i => ((hV.reading i).mono (by linarith)).sub (hg i),?_⟩
  exact (m_sub_le (fun i => (hV.reading i).bounded) (fun i => (hg i).bounded) _).trans
    (add_le_add hV.unit.le ((le_add_of_nonneg_left (prediction_nonneg ..)).trans hX.total))

variable {u : Ultrafilter ℕ} {R : ℕ → ℝ} {a p d A : ℝ}

theorem mesh (hs : Tendsto R u atTop) :
    Tendsto (fun i => R i / ⌊R i⌋₊) u (𝓝 1) := by
  simpa only [Function.comp_apply,inv_div,inv_one] using
    (tendsto_nat_floor_div_atTop.comp hs).inv₀ one_ne_zero

private theorem remote (hs : Tendsto R u atTop) (ht : 0 < t)
    {q : ℕ → ℕ} (hq : Tendsto (fun i => (q i:ℝ)/⌊R i⌋₊) u (𝓝 t)) :
    ∀ᶠ i in u, 8*⌊t/32*R i⌋₊ < q i := by
  have hl := (mesh hs).const_mul (8*(t/32))
  have hh := hl.eventually_lt hq (by linarith)
  filter_upwards [hh,hs.eventually_ge_atTop 1] with i hi hi'
  have hn : 0 < (⌊R i⌋₊:ℝ) := Nat.cast_pos.mpr (Nat.floor_pos.mpr hi')
  rw [← mul_div_assoc,div_lt_div_iff_of_pos_right hn] at hi
  rw [← Nat.cast_lt (α := ℝ),Nat.cast_mul,Nat.cast_ofNat]
  have hpos : 0 < R i := zero_lt_one.trans_le hi'
  exact (mul_le_mul_of_nonneg_left (Nat.floor_le (by positivity : 0 ≤ t/32*R i))
    (by norm_num : (0:ℝ) ≤ 8)).trans_lt (by rwa [← mul_assoc])

theorem decay (hν : IsFreeBoundaryState betaChi ν) (ht : Current.BoundedTwist)
    (hs : Tendsto R u atTop) (ha : 0 < a) (hd : 4 < d) (hp : d < p) (hA : 0 ≤ A) (U : ℝ) :
    ∃ b ≥ a, ∃ D > (0:ℝ), ∀ (V : ℕ → Fin 3 → Observable) (X : ℕ → Observable),
      (∀ᶠ i in u, Trial ν (R i) (V i) ∧ Fee (R i) U (X i)) →
      (∀ j, Decay ν u R a p A (fun i => V i j-grad (R i) (X i) j)) →
      ∀ j, Decay ν u R b d D (fun i => V i j-grad (R i) (center (X i)) j) := by
  obtain ⟨C,hC,hc⟩ := Shell.mirror_bound_of_twist hν ht
  obtain ⟨B,hB⟩ := eventually_atTop.mp
    (decay_small hν ht hs ha (by linarith : 0 ≤ p) hp hA (1+4*U))
  let b := max a (32*max 1 B)
  refine ⟨b,le_max_left ..,C*32^d,by positivity,fun V X hx hv j t ht' q hq => ?_⟩
  have ht₀ := ha.trans_le ((le_max_left ..).trans ht')
  have hu : max 1 B ≤ t/32 := by
    rw [le_div_iff₀' (by norm_num : (0:ℝ)<32)]
    exact (le_max_right ..).trans ht'
  have hu' := (le_max_left ..).trans hu
  have hw := hB (t/32) ((le_max_right ..).trans hu) (fun i => V i - grad (R i) (X i))
    (by
      filter_upwards [hx,hs.eventually_ge_atTop 2] with i h hi
      exact difference hν h.1 h.2 hi) hv
  let Y i := V i j - grad (R i) (center (X i)) j
  let g i := mirror ν (Y i) (q i)
  have hlim : Icc (0:ℝ) (C*32^d*(1/t)^d) ∈ u.map g := by
    apply Ultrafilter.mem_map.mpr
    filter_upwards [hx,hw,remote hs ht₀ hq,hs.eventually_ge_atTop 2] with i hi hw' hq' hs'
    have hi' : R i ≤ t/32 * R i := le_mul_of_one_le_left (by linarith) hu'
    have hr : Reading ν (t/32 * R i) (Y i) := by
      have h₁ := (centered hν hi.2).1.grad hν (by linarith) (R i) j
      exact ((hi.1.reading j).mono (by linarith)).sub (h₁.mono (by linarith))
    have hy : prediction (Y i) ⌊t/32*R i⌋₊ ≤ (t/32)^(-d) :=
      (prediction_le_m _ (V i-grad (R i) (center (X i))) j).trans
        ((preserve hi.1 hi.2 hs' hi').trans hw')
    have hn : 0 < ⌊t/32*R i⌋₊ := Nat.floor_pos.mpr (by linarith)
    refine ⟨mirror_nonneg ..,(hc _ hn _ hr.inBox.measurable hr.inBox.memLp hr.support _ hq').trans
      ((mul_le_mul_of_nonneg_left hy hC.le).trans_eq ?_)⟩
    rw [Real.rpow_neg (by positivity),← Real.inv_rpow (by positivity),inv_div,
      show 32/t = 32*(1/t) by ring,Real.mul_rpow (by norm_num) (by positivity),mul_assoc]
  obtain ⟨y,hy,hy'⟩ := isCompact_Icc.ultrafilter_le_nhds' _ hlim
  exact ⟨y,hy',hy.2⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.WallFilter.Average
end
