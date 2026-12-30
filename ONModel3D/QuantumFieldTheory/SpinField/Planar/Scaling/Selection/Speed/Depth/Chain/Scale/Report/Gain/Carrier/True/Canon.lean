module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Potential
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Feedback.Vector
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Limit.Excise.Projection
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Transport.Truncate
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Orbit.Moment.Cylinder
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The canonical layers of a vector are the increments of its
projections to growing boxes. They add up to the vector, and the root
gradient is the sum of the one-site differences of all translates. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier

open Finset Filter MeasureTheory Reference
open StatisticalMechanics (eventually_subset_box)
open Meet.Reading (Hilbert)
open Meet.Restart
open Meet.Restart.Layer (translate)
open Real (exp)
open Recovery.Letter (Word)
open scoped Classical Topology ENNReal

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {p : Letters A}

/-- The projection before the box r. -/
@[expose] def inner (hp : ∀ S x, 0 < entries p S x) (V : Hilbert p) : ℕ → Hilbert p
  | 0 => 0
  | r+1 => (Hilbert.sample p hp).localize (box r) V

@[expose] def canon (hp : ∀ S x, 0 < entries p S x) (V : Hilbert p) (r : ℕ) : Word A r → ℝ :=
  fun y => (Hilbert.sample p hp).average (box r) y (V - inner hp V r)

variable (hp : ∀ S x, 0 < entries p S x) (V : Hilbert p)

theorem expand_canon (r : ℕ) : (Hilbert.tests p).expand (box r) (canon hp V r) =
    (Hilbert.sample p hp).localize (box r) V - inner hp V r := by
  refine ((Hilbert.sample p hp).localize_apply (box r) (V - inner hp V r)).symm.trans ?_
  rw [map_sub]
  refine congrArg (fun X : Hilbert p => (Hilbert.sample p hp).localize (box r) V - X) ?_
  cases r with
  | zero => exact map_zero _
  | succ r => exact (Hilbert.sample p hp).localize_large (Critical.Cut.box_subset (Nat.le_succ r)) V

theorem canon_sum (n : ℕ) : ∑ r ∈ range (n+1), (Hilbert.tests p).expand (box r) (canon hp V r) =
    (Hilbert.sample p hp).localize (box n) V := by
  induction n with
  | zero =>
    rw [sum_range_one,expand_canon,inner,sub_zero]
  | succ n ih =>
    rw [sum_range_succ,ih,expand_canon,inner,add_sub_cancel]

/-- Exponential increments of the projections give an exponential budget. -/
theorem canon_decays {k : ℕ} {c D : ℝ} (hc : 0 < c)
    (h₀ : lpNorm ((Hilbert.sample p hp).localize (box 0) V) k p.toMeasure ≤ D)
    (h : ∀ r : ℕ, lpNorm ((Hilbert.sample p hp).localize (box (r+1)) V -
      (Hilbert.sample p hp).localize (box r) V : Hilbert p) k p.toMeasure ≤ D*exp (-(c*(r+1:ℕ)))) :
    Decays p k (c/2) (D*(1-exp (-(c/2)))⁻¹) (canon hp V) := by
  have hr : exp (-(c/2)) < 1 := Real.exp_lt_one_iff.mpr (by linarith only [hc])
  have hb (r : ℕ) : exp (c/2*(r:ℝ))*layer_size p k (canon hp V) r ≤ D*exp (-(c/2))^r := by
    rw [← Real.exp_natCast_mul]
    cases r with
    | zero =>
      rw [layer_size,expand_canon,inner,sub_zero]
      simpa using h₀
    | succ r =>
      rw [layer_size,expand_canon,inner]
      refine (mul_le_mul_of_nonneg_left (h r) (Real.exp_pos _).le).trans_eq ?_
      rw [mul_left_comm,← Real.exp_add]
      congr 2
      ring
  have hs : Summable fun r : ℕ => D*exp (-(c/2))^r :=
    (summable_geometric_of_lt_one (Real.exp_pos _).le hr).mul_left D
  have hn (r : ℕ) : 0 ≤ exp (c/2*(r:ℝ))*layer_size p k (canon hp V) r :=
    mul_nonneg (Real.exp_pos _).le lpNorm_nonneg
  have hh := Summable.of_nonneg_of_le hn hb hs
  refine ⟨hh,(hh.tsum_le_tsum hb hs).trans_eq ?_⟩
  rw [tsum_mul_left,tsum_geometric_of_lt_one (Real.exp_pos _).le hr]

theorem canon_hasSum {k : ℕ} {d D : ℝ} (hd : 0 < d) (hk : 2 ≤ k) (hf : Decays p k d D (canon hp V)) :
    HasSum (fun r => (Hilbert.tests p).expand (box r) (canon hp V r)) V := by
  have hs : Summable fun r => (Hilbert.tests p).expand (box r) (canon hp V r) := by
    refine Summable.of_norm_bounded hf.summable fun r => ?_
    refine (Meet.Reading.Orbit.Moment.two_le hk (Transport.expand_memLp p (box r) (canon hp V r) k)).trans ?_
    exact le_mul_of_one_le_left lpNorm_nonneg (Real.one_le_exp (by positivity))
  have h₁ : Tendsto (fun n => (Hilbert.sample p hp).localize (box n) V) atTop
      (𝓝 (∑' r, (Hilbert.tests p).expand (box r) (canon hp V r))) := by
    refine (hs.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)).congr fun n => ?_
    exact canon_sum hp V n
  have h₂ := hs.hasSum
  rwa [tendsto_nhds_unique h₁ (full_localize hp V)] at h₂

/-- The gradient sums the one-site differences over all translates. -/
theorem canon_gradient (h : Homogeneous p) {k : ℕ} {d D : ℝ} (hd : 0 < d) (hk : 2 ≤ k)
    (hf : Decays p k d D (canon hp V)) (i : Site) :
    HasSum (fun u => Layer.difference p i (translate h u V)) (gradient h (canon hp V) i) := by
  obtain ⟨m,hm⟩ := (eventually_subset_box {i}).exists
  have hi : i ∈ box m := hm (mem_singleton_self i)
  let F (x : ℕ × Site) := Layer.difference p i (atom h (canon hp V) x.1 x.2)
  have hz (r : ℕ) {u : Site} (hu : u ∉ box (m+r)) : F (r,u) = 0 := atom_difference h _ hi hu
  have hs : Summable fun x => ‖F x‖ := by
    refine (summable_prod_of_nonneg fun _ => norm_nonneg _).mpr ⟨fun r => ?_,?_⟩
    · exact summable_of_ne_finset_zero (s := box (m+r)) fun u hu => by rw [hz r hu,norm_zero]
    · have hw := sum_card_weight hd (u := layer_size p k (canon hp V)) (fun _ => lpNorm_nonneg)
        hf.summable m
      refine Summable.of_nonneg_of_le (fun _ => tsum_nonneg fun _ => norm_nonneg _) (fun r => ?_)
        (hw.mul_left 2)
      rw [tsum_eq_sum (s := box (m+r)) fun u hu => by rw [hz r hu,norm_zero]]
      refine (sum_le_sum (g := fun _ => 2*layer_size p k (canon hp V) r) fun u _ => ?_).trans_eq ?_
      · refine (Layer.difference_bound i _).trans (mul_le_mul_of_nonneg_left ?_ zero_le_two)
        refine (Meet.Reading.Orbit.Moment.two_le hk (atom_memLp h _ r u k)).trans_eq ?_
        exact Layer.translate_norm h u _ k
      · rw [sum_const,nsmul_eq_mul]
        ring
  have hF := hs.of_norm
  have he : ∑' x, F x = gradient h (canon hp V) i := hF.tsum_prod
  have ht : HasSum (F ∘ Prod.swap) (gradient h (canon hp V) i) :=
    (Equiv.prodComm Site ℕ).hasSum_iff.mpr (hF.hasSum_iff.mpr he)
  refine ht.prod_fiberwise fun u => ?_
  exact (Layer.difference p i).hasSum ((translate h u).hasSum (canon_hasSum hp V hd hk hf))

/-- A sum over growing boxes which agrees with the logarithmic weights
up to a small one-site difference identifies the potential. -/
theorem canon_potential (h : Homogeneous p) {k : ℕ} {d D : ℝ} (hd : 0 < d) (hk : 2 ≤ k)
    (hf : Decays p k d D (canon hp V)) {n : ℕ → ℕ} (hn : Tendsto n atTop atTop)
    (ht : ∀ i, Tendsto (fun N => Layer.difference p i (whole p N) -
      ∑ u ∈ box (n N), Layer.difference p i (translate h u V)) atTop (𝓝 0)) :
    Potential h (canon hp V) := by
  intro i
  have hb : Tendsto (fun N => box (n N)) atTop atTop :=
    (tendsto_atTop_finset_of_monotone (fun _ _ => Critical.Cut.box_subset) fun x => by
      obtain ⟨m,hm⟩ := (eventually_subset_box {x}).exists
      exact ⟨m,hm (mem_singleton_self x)⟩).comp hn
  have h₁ := (ht i).add ((canon_gradient hp V h hd hk hf i).comp hb)
  rw [zero_add] at h₁
  exact h₁.congr fun N => sub_add_cancel _ _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier
end
