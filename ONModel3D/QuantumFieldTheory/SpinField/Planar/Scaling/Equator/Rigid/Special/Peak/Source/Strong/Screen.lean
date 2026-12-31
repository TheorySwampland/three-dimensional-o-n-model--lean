module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Strong.Annulus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The pressure comparison on integer grids applies to any fixed
physical annulus. Both the observation radius and separation ratio
are specified before the lattice is sent to the primary law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Strong

open Filter MeasureTheory Real Set Critical NonGaussian
open Equator.Quiet.Profile.Insertion (Frame PositiveSource)
open Equator.Quiet.Profile
open QFTInfra.Foundation (Point)
open Stress.Fixed (Observable)
open Stress.Fixed.Gap.Report (unit unit_pos)
open StatisticalMechanics
open scoped Topology
open scoped Classical

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {u : Ultrafilter ℕ}
    {F : ℕ → Frame} {X : ℕ → Observable} {b : ℝ}

theorem screen (h : Cloud.Setup u F ν X)
    (G : Axis.Purity.Insert.Grid h.free u (Cloud.time F))
    (hQ : G.Q ∈ primaryLaws ν G.F G.p) (hb : 0 < b) : Screens u F b := by
  intro m
  obtain ⟨K,hK,O,ho,hO,N₀,h₀⟩ := Shield.screen h.free G.raw G.probe
    (Set.singleton_subset_iff.mpr hQ) isCompact_singleton m
  obtain ⟨D,hD,hd⟩ := price_unit h.free
  obtain ⟨q,hq⟩ := exists_nat_gt (max 2 (K*D/b))
  have hq' : 2 ≤ q := by
    exact_mod_cast (show (2:ℝ) ≤ q from (le_max_left _ _).trans hq.le)
  obtain ⟨C,hC,hc⟩ := h₀ q hq'
  refine ⟨C,hC,1024^2*(q:ℝ),by exact_mod_cast (show 1 ≤ 1024^2*q by omega),?_⟩
  intro R hR A hA
  have hm : 1024^2*q ≤ ⌈R⌉₊ := by exact_mod_cast (hR.trans (Nat.le_ceil R))
  have hr : 1 ≤ R := (show (1:ℝ) ≤ 1024^2*(q:ℝ) by
    exact_mod_cast (show 1 ≤ 1024^2*q by omega)).trans hR
  have hv := widths G hQ (ho.mem_nhds (hO (Set.mem_singleton _)))
    (show 0 < 4*R*A by positivity)
  filter_upwards [h.smooth,h.limit.eventually_le_const one_pos,h.top.eventually_ge_atTop 0,
    (tendsto_exp_atTop.comp h.top).eventually_ge_atTop (N₀:ℝ),
    Filter.Eventually.filter_mono h.large hv] with i hρ hρ' ht hl hw
  intro B f hf hs
  change 0 ≤ (F i).t at ht
  let n := ⌈A*exp (F i).t⌉₊
  have he : exp (F i).t ≤ n :=
    (le_mul_of_one_le_left (exp_pos _).le hA).trans (Nat.le_ceil _)
  have hn : N₀ ≤ n := Nat.cast_le.mp (hl.trans he)
  have hi : 1 ≤ (q:ℝ) := by exact_mod_cast (show 1 ≤ q by omega)
  have hq₁ : A*exp (F i).t ≤ ((q*n:ℕ):ℝ) := by
    rw [Nat.cast_mul]
    exact (Nat.le_ceil _).trans (le_mul_of_one_le_left (Nat.cast_nonneg _) hi)
  have hq₂ : ((⌈R⌉₊*n:ℕ):ℝ) ≤ 4*R*A*exp (F i).t := outer_size hr hA ht
  have hsmall : (F i).ρ + exp (-(F i).t) ≤ 2 :=
    by linarith only [hρ',exp_le_one_iff.mpr (neg_nonpos.mpr ht)]
  refine ⟨hρ,hsmall,⟨q*n,⌈R⌉₊*n,hq₁,hq₂,?_⟩,hs⟩
  have hK' : K*(unit ν n)⁻¹ ≤ (q:ℝ)*(b*(F i).cellUnit) := by
    have hKD := (div_lt_iff₀ hb).mp ((le_max_right _ _).trans_lt hq)
    refine (mul_le_mul_of_nonneg_left (hd _ (h.state i) _ he) hK.le).trans ?_
    rw [← mul_assoc,← mul_assoc]
    exact mul_le_mul_of_nonneg_right hKD.le (F i).cellUnit_pos.le
  have hs' := hc _ hm n hn (fun j hj hw' => hw j
    (he.trans (Nat.cast_le.mpr ((Nat.le_mul_of_pos_left _ (by omega : 0 < q)).trans hj)))
    ((Nat.cast_le.mpr hw').trans hq₂)) _ hK' _ (Frame.site_nonneg hρ hf.nonneg)
    (fun z hz => site_floor hρ hsmall hf hs hr hA hq₂ (Finset.mem_sdiff.mp hz).1)
  exact hs'.mono fun _ hΩ => screened_mono hΩ
    (div_le_div_of_nonneg_left hC.le (pow_pos (zero_lt_one.trans_le hr) _)
      (pow_le_pow_left₀ (zero_le_one.trans hr) (Nat.le_ceil _) _))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Strong
end
