module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Micro
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Prediction.Product
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Moment
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! High moments of a sum of shifted copies of one nonnegative reading in
a free cube. The high moment of one copy is paid once per position, all
other terms only with its mean. The constant does not depend on the
number of positions. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin

open Finset MeasureTheory StatisticalMechanics
open Critical Stress.Fixed Stress.Fixed.Construction
open NonGaussian (betaChi)
open Thermal.Exclusion.Wall.Prediction (Pin)
open Stress.Fixed.Construction.Mesh.Root.Block (mem_move_box)
open scoped Classical

local notation "Ω" => SpinConfiguration 2
local notation "θ" => StatisticalMechanics.shift (N := 2)

variable {H : ℝ} {r R : ℕ} {F : Ω → ℝ}

theorem apart_product (hH : 0 < H) (hp : Pin H) (hr : 1 ≤ r) (hF : IsBoundedObservable F)
    (h₀ : ∀ σ, 0 ≤ F σ) (hs : DependsOn F (box r : Set Site)) {ι : Type} [Fintype ι] {z : ι → Site}
    (hz : Pairwise fun i j => 16*(r:ℝ) < dist (z i) (z j))
    (hl : ∀ i, move (z i) (box (4*r)) ⊆ box (4*R)) (k : ι → ℕ) :
    ∫ σ, ∏ i, F (θ (z i) σ)^k i ∂(freeCube R).toMeasure ≤
      (max H 1)^(∑ i, k i)*∏ i, ∫ σ, F σ^k i ∂(freeCube r).toMeasure := by
  let K := {i // k i ≠ 0}
  have hpow (n : ℕ) : IsBoundedObservable fun σ => F σ^n := by
    obtain ⟨B,hB⟩ := hF.2
    refine ⟨hF.1.pow_const n,B^n,fun σ => ?_⟩
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (hB σ) n
  have h : WallGate.Family (box (4*R)) (fun i : K => move (z i.val) (box (4*r)))
      (fun i => move (z i.val) (box r)) (fun i => move (z i.val) (cubeWall (4*r))) := by
    refine ⟨fun i => hl i.val,fun i j hij => Finset.disjoint_left.mpr fun x hx hx' => ?_,
      fun _ => Finset.map_subset_map.mpr (Cut.box_subset (by omega)),
      fun _ => Finset.map_subset_map.mpr Finset.sdiff_subset,
      fun _ => (Finset.disjoint_map _).mpr (WallGate.cube_disjoint hr),
      fun _ => Finset.inter_subset_left.trans (WallGate.moved_inside _ (by omega))⟩
    have h₁ := (mem_move_box ..).mp hx
    have h₂ := (mem_move_box ..).mp hx'
    have h₃ := hz fun he => hij (Subtype.ext he)
    have h₄ := dist_triangle_left (z i.val) (z j.val) x
    rw [dist_eq_norm x,dist_eq_norm x] at h₄
    push_cast at h₁ h₂
    have : (0:ℝ) ≤ r := Nat.cast_nonneg _
    linarith only [h₁,h₂,h₃,h₄,this]
  have hu := h.bounded_estimate NonGaussian.Threshold.betaChi_pos.le ⟨0,WallGate.origin_mem _⟩
    (C := fun _ => H) (F := fun i => (fun σ => F σ^k i.val) ∘ θ (z i.val))
    (fun _ => hH) (fun i => (hp _ hr).move_by (z i.val))
    (fun i => (hpow _).translate (z i.val))
    (fun i => shift_dependsOn (fun σ τ e => congrArg (· ^ k i.val) (hs e)) (z i.val))
  have he (i : K) := WallGate.shifted_integral (hpow (k i.val)).1.abs (z i.val) (box (4*r))
  simp only [Function.comp_apply] at hu
  simp only [he] at hu
  have habs (σ : Ω) (n : ℕ) : |F σ^n| = F σ^n := abs_of_nonneg (pow_nonneg (h₀ σ) n)
  simp only [habs,prod_const,card_univ] at hu
  have hall {f : ι → ℝ} (hf : ∀ i, k i = 0 → f i = 1) : ∏ i : K, f i.val = ∏ i, f i := by
    rw [← Finset.prod_subtype (univ.filter fun i => k i ≠ 0) (by simp) f,
      prod_filter_of_ne (p := fun i => k i ≠ 0) fun i _ hi hk => hi (hf i hk)]
  have h₁ (σ : Ω) : ∏ i : K, F (θ (z i.val) σ)^k i.val = ∏ i, F (θ (z i) σ)^k i :=
    hall (f := fun i => F (θ (z i) σ)^k i) fun i hi => by rw [hi,pow_zero]
  have h₂ : ∏ i : K, ∫ σ, F σ^k i.val ∂(freeCube r).toMeasure =
      ∏ i, ∫ σ, F σ^k i ∂(freeCube r).toMeasure :=
    hall (f := fun i => ∫ σ, F σ^k i ∂(freeCube r).toMeasure) fun i hi => by
      simp only [hi,pow_zero,integral_const,probReal_univ,smul_eq_mul,mul_one]
  simp only [h₁] at hu
  refine hu.trans ?_
  change H^Fintype.card K*∏ i : K, ∫ σ, F σ^k i.val ∂(freeCube r).toMeasure ≤ _
  rw [h₂]
  refine mul_le_mul_of_nonneg_right ?_ (prod_nonneg fun i _ => integral_nonneg fun σ =>
    pow_nonneg (h₀ σ) _)
  refine (pow_le_pow_left₀ hH.le (le_max_left H 1) _).trans
    (pow_le_pow_right₀ (le_max_right H 1) ?_)
  calc
    _ = ∑ i : K, 1 := by rw [sum_const,card_univ,smul_eq_mul,mul_one]
    _ ≤ ∑ i : K, k i.val := sum_le_sum fun i _ => Nat.one_le_iff_ne_zero.mpr i.property
    _ ≤ _ := by
      rw [← Finset.sum_subtype (univ.filter fun i => k i ≠ 0) (by simp) k]
      exact sum_le_sum_of_subset (filter_subset _ _)

/-- Positions on a grid. Copies closer than sixteen radii are put into
finitely many classes. -/
theorem growth (hH : 0 < H) (hp : Pin H) (w q : ℕ) (hq : 0 < q) : ∃ C > (0:ℝ), ∀ {r R t n : ℕ}
    {F : Ω → ℝ}, 1 ≤ r → 16*r < t*q → IsBoundedObservable F → (∀ σ, 0 ≤ F σ) →
    DependsOn F (box r : Set Site) → (∀ e ∈ box n, move (t • e) (box (4*r)) ⊆ box (4*R)) →
      ∫ σ, (∑ e ∈ box n, F (θ (t • e) σ))^(w+1) ∂(freeCube R).toMeasure ≤
        C*((box n).card*(∫ σ, F σ^(w+1) ∂(freeCube r).toMeasure)+
          ((box n).card*∫ σ, F σ ∂(freeCube r).toMeasure)^(w+1)) := by
  obtain ⟨C,hC,hmoment⟩ := dominated_moment w
  have hC' : 0 < C := zero_lt_one.trans_le hC
  let : NeZero q := ⟨hq.ne'⟩
  let I := Fin 3 → ZMod q
  let N : ℝ := Fintype.card I
  refine ⟨N^w*(N*(C*(max H 1)^(w+1))),by positivity,?_⟩
  intro r R t n F hr hq' hF h₀ hs hl
  obtain ⟨B,hB⟩ := hF.2
  let A := ∫ σ, F σ^(w+1) ∂(freeCube r).toMeasure
  let a := ∫ σ, F σ ∂(freeCube r).toMeasure
  let M : ℝ := (box n).card
  have hA : 0 ≤ A := integral_nonneg fun σ => pow_nonneg (h₀ σ) _
  have ha : 0 ≤ a := integral_nonneg h₀
  let g (e : Site) : I := fun i => (e i : ZMod q)
  let J (c : I) := (box n).filter fun e => g e = c
  have hm (e : Site) : Measurable fun σ => F (θ (t • e) σ) :=
    hF.1.comp (continuous_shift _).measurable
  have hclass (c : I) : ∫ σ, (∑ e ∈ J c, F (θ (t • e) σ))^(w+1) ∂(freeCube R).toMeasure ≤
      C*(max H 1)^(w+1)*(M*A+(M*a)^(w+1)) := by
    have hz : Pairwise fun i j : ↥(J c) => 16*(r:ℝ) < dist (t • i.val) (t • j.val) := by
      intro i j hij
      have hne : i.val ≠ j.val := fun h => hij (Subtype.ext h)
      obtain ⟨l,hl⟩ : ∃ l, i.val l ≠ j.val l := by
        by_contra! hh
        exact hne (funext hh)
      have he : ((i.val l-j.val l:ℤ) : ZMod q) = 0 := by
        have h₁ := congrFun ((mem_filter.mp i.property).2.trans
          (mem_filter.mp j.property).2.symm) l
        rw [Int.cast_sub]
        exact sub_eq_zero.mpr h₁
      have hd : (q:ℤ) ≤ |i.val l-j.val l| :=
        Int.le_of_dvd (abs_pos.mpr (sub_ne_zero.mpr hl))
          ((dvd_abs _ _).mpr ((ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mp he))
      have hc : |((t • i.val) l-(t • j.val) l:ℤ)| ≤ dist (t • i.val) (t • j.val) := by
        rw [dist_eq_norm]
        have := norm_le_pi_norm (t • i.val-t • j.val) l
        rwa [Pi.sub_apply,Int.norm_eq_abs,← Int.cast_abs] at this
      have he' : |((t • i.val) l-(t • j.val) l:ℤ)| = t*|i.val l-j.val l| := by
        simp only [Pi.smul_apply,nsmul_eq_mul]
        rw [← mul_sub,abs_mul,Nat.abs_cast]
      rw [he'] at hc
      refine lt_of_lt_of_le ?_ hc
      have h₂ : ((16*r:ℕ):ℤ) < t*|i.val l-j.val l| :=
        (by exact_mod_cast hq' : ((16*r:ℕ):ℤ) < t*q).trans_le
          (mul_le_mul_of_nonneg_left hd (Int.natCast_nonneg _))
      exact_mod_cast h₂
    have h := hmoment (ρ := (freeCube r).toMeasure) (μ := (freeCube R).toMeasure) (g := F) (B := B)
      (ι := ↥(J c)) (f := fun e σ => F (θ (t • e.val) σ)) hF.1 h₀
      (fun σ => (le_abs_self _).trans (hB σ)) (fun e => hm _) (fun _ _ => h₀ _)
      (fun _ _ => (le_abs_self _).trans (hB _)) (zero_le_one.trans (le_max_right H 1))
      (apart_product hH hp hr hF h₀ hs hz fun e => hl _ (mem_filter.mp e.property).1)
    have hcard : (Fintype.card ↥(J c):ℝ) ≤ M := by
      rw [Fintype.card_coe]
      exact Nat.cast_le.mpr (card_le_card (filter_subset _ _))
    have hsum (σ : Ω) : ∑ e : ↥(J c), F (θ (t • e.val) σ) = ∑ e ∈ J c, F (θ (t • e) σ) :=
      sum_coe_sort (J c) fun e => F (θ (t • e) σ)
    simp only [hsum] at h
    refine h.trans (mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_right hcard hA)
      (pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg _) ha)
        (mul_le_mul_of_nonneg_right hcard ha) _)) (by positivity))
  have hpoint (σ : Ω) : (∑ e ∈ box n, F (θ (t • e) σ))^(w+1) ≤
      N^w*∑ c : I, (∑ e ∈ J c, F (θ (t • e) σ))^(w+1) := by
    have h := pow_sum_div_card_le_sum_pow (s := (univ : Finset I))
      (f := fun c => ∑ e ∈ J c, F (θ (t • e) σ)) (fun c _ => sum_nonneg fun e _ => h₀ _) w
    have hN : (0:ℝ) < N^w := by positivity
    rw [card_univ,div_le_iff₀ hN,sum_fiberwise] at h
    exact h.trans_eq (mul_comm _ _)
  have hi (s : Finset Site) : Integrable (fun σ => (∑ e ∈ s, F (θ (t • e) σ))^(w+1))
      (freeCube R).toMeasure := by
    have hb : IsBoundedObservable fun σ => (∑ e ∈ s, F (θ (t • e) σ))^(w+1) := by
      obtain ⟨B',hB'⟩ := (bounded_sum s fun e _ => shift_bounded hF (t • e)).2
      refine ⟨(measurable_sum _ fun e _ => hm e).pow_const _,B'^(w+1),fun σ => ?_⟩
      rw [abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) (hB' σ) _
    exact hb.integrable _
  refine (integral_mono (hi _) ((integrable_finsetSum _ fun c _ => hi (J c)).const_mul _)
    hpoint).trans ?_
  rw [integral_const_mul,integral_finsetSum _ fun c _ => hi (J c)]
  refine (mul_le_mul_of_nonneg_left (sum_le_card_nsmul _ _ _ fun c _ => hclass c)
    (by positivity)).trans_eq ?_
  rw [card_univ,nsmul_eq_mul]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin
