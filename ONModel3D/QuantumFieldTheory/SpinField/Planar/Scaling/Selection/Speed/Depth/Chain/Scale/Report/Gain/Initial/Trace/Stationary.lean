module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Trace.Selection
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Reflect.Stable.Count
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A fixed number of separated alarms suffices at the stationary endpoint. The two-region estimate pays their joint probability without a spin realization. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Trace

open Finset MeasureTheory StatisticalMechanics Reference
open Carrier.Tier (Route)
open Recovery.Letter (Word)
open UniqueCFT.Report (Law)
open Reflect.Readout (Reads Separated expect)
open scoped Classical
open Filter Real
open scoped Topology
local notation "Ω" => SpinConfiguration 2

variable {A : Type} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {ν : ProbabilityMeasure Ω} {M : ℕ} {η ε : ℝ}

private def flag {S : Finset Site} (E : Set (Pattern A S)) (w : Site → A) : ℝ :=
  if S.restrict w ∈ E then 1 else 0

omit [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A] in
private theorem flag_reads {S : Finset Site} (E : Set (Pattern A S)) : Reads S (flag E) := by
  refine ⟨?_,fun _ => by unfold flag; split <;> simp,fun _ => by unfold flag; split <;> simp⟩
  intro x y h
  have he : S.restrict x = S.restrict y := funext fun j => h _ j.property
  unfold flag
  rw [he]

omit [Nonempty A] in
private theorem flag_mean (p : Letters A) {S : Finset Site} (E : Set (Pattern A S)) :
    expect p (flag E) = p.toMeasure.real (cylinder S E) := by
  rw [← chance_cylinder,chance_eq]
  exact Meet.Bulk.cylinder p (fun x => if x ∈ E then 1 else 0)

omit [Nonempty A] in
private theorem flag_product (p : Letters A) (I : Finset Site) {V : Site → Finset Site}
    (E : ∀ i, Set (Pattern A (V i))) :
    p.toMeasure.real (⋂ i ∈ I, cylinder (V i) (E i)) =
      expect p (fun w => ∏ i ∈ I, flag (E i) w) := by
  let D (i) := cylinder (α := fun _ : Site => A) (V i) (E i)
  have hm : MeasurableSet (⋂ i ∈ I, D i) := I.finite_toSet.measurableSet_biInter
    fun i _ => (Set.toFinite (E i)).measurableSet.preimage (measurable_restrict _)
  have h (w : Site → A) : (∏ i ∈ I, flag (E i) w) = (⋂ i ∈ I, D i).indicator (fun _ => (1:ℝ)) w := by
    by_cases hw : w ∈ ⋂ i ∈ I, D i
    · rw [Set.indicator_of_mem hw]
      exact prod_eq_one fun i hi => ite_eq_left (Set.mem_iInter₂.mp hw i hi)
    rw [Set.indicator_of_notMem hw]
    simp only [Set.mem_iInter,not_forall] at hw
    obtain ⟨i,hi,hw⟩ := hw
    exact prod_eq_zero hi (ite_eq_right hw)
  unfold Reflect.Readout.expect
  simp_rw [h]
  rw [integral_indicator hm,integral_const,smul_eq_mul,mul_one,measureReal_restrict_apply_univ]

theorem stationary_selection (u : Rate ν η M) (hε : 0 < ε) :
    ∀ᶠ d in 𝓝[>] (0:ℝ), ∀ p : Letters A,
      Separated p d (ε/40) ((quota M:ℝ)+1) →
      SelectionBound p (u.h d) (spacing (ε/20) d) (quota M)
        (d^(-(1/9:ℝ))) (d^(3/8:ℝ)) (d^(6*(M:ℝ)+1)/2) := by
  obtain ⟨δ,hδ,hδ',hb⟩ := Reflect.Readout.stationary_crowded 1
  have hh := (Poly.const (show (0:ℝ) ≤ 32 by norm_num)).mul
    ((u.poly.add (Poly.const zero_le_one)).add (Poly.const zero_le_one))
  filter_upwards [close_to_zero hδ,hh.absorb (show 0 < ε/20 by positivity)]
    with d hd hu p hp
  obtain ⟨hj,hm,_⟩ := hb hd.1 hd.2.le (K := quota M) (J := (quota M:ℝ)+1) le_rfl
  obtain ⟨t,ht,hr,hs⟩ := wall (h := u.h d+1) hd.1 (by omega)
    (by simpa only [Nat.cast_add,Nat.cast_one] using hu) 0
  simp only [Recovery.Layer.Band.Tree.combine,Stress.Fixed.Construction.Mesh.Root.Block.width,
    mul_zero,zero_add,mul_one,add_zero,Nat.cast_one,one_mul] at ht hr hs
  have hgap : (u.h d:ℝ)+1 ≤ d^(ε/40)*t := by
    rw [Nat.cast_add,Nat.cast_one,div_le_iff₀ (Nat.cast_pos.mpr (by omega))] at hr
    exact hr.trans (mul_le_mul_of_nonneg_right
      (rpow_le_rpow_of_exponent_ge hp.pos hp.small (by linarith only [hε])) (Nat.cast_nonneg _))
  apply selection_of_windows
  intro T hT E he
  have hu₀ := rpow_nonneg hp.pos.le (1/6:ℝ)
  have hu₁ := rpow_le_one hp.pos.le hp.small (by norm_num : (0:ℝ) ≤ 1/6)
  have hw := quota_cost M hd.1 (hd.2.le.trans hδ') one_pos
    (by rw [one_mul]; exact rpow_le_one hp.pos.le hp.small (by norm_num)) (Nat.cast_nonneg _) hT
  rw [one_mul] at hw
  refine le_trans (Clump.crowded_bound _ hu₀ ?_) hw
  intro I hsub hI hsep
  rw [flag_product,← hI]
  refine hp.selection (f := fun i => flag (E i)) (by omega) hgap hu₀ hu₁ (by rwa [hI])
    (fun _ _ => flag_reads _) (fun i hi => ?_) ?_
  · rw [flag_mean]
    exact (mul_le_mul_of_nonneg_left (he i (hsub hi)) zero_le_two).trans hm
  intro i hi j hj hij
  exact lt_of_lt_of_le (by linarith only [hs,Nat.cast_nonneg (α := ℝ) t]) (hsep hi hj hij)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Trace
end
