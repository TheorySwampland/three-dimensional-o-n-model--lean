module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spectrum.Density
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Series
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Quadratic.Summable
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Orbit.Moment.Cylinder
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

/-! Sum the high part of a fixed source at a chosen moment order. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spectrum

open Finset Filter MeasureTheory Reference Carrier Carrier.Balance
open Meet.Reading (Hilbert)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Recovery.Letter (Word)
open Recovery.Letter.Restart.Symmetry (Group3)
open Tier (Slim Symmetric Respects lo)
open Real (exp)
open scoped Classical Topology

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {m n r k j a i t : ℕ} {p : Letters A} {β : Group3 →* Equiv.Perm A}
    {K : Channel (width m) A} {V W X Y Z : Hilbert p} {d D c C b B e E : ℝ}

variable {x : Base β K p}

open Meet.Reading.Orbit.Moment (two_le)

section

theorem exp_small (hd : 0 < d) (D : ℝ) :
    Tendsto (fun n : ℕ => D*exp (-(d*n))) atTop (𝓝 0) := by
  have ht : Tendsto (fun n : ℕ => d*(n:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop hd
  simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.comp ht).const_mul D

omit [Fintype A] [MeasurableSingletonClass A] [Nonempty A] in
theorem norm_decay {F : ℕ → Hilbert p} (hd : 0 < d) (hk : 2 ≤ k)
    (hf : ∀ n : ℕ, NormLE p k (D*exp (-(d*n))) (F n)) :
    Tendsto F atTop (𝓝 0) :=
  squeeze_zero_norm (fun n => (two_le hk (hf n).1).trans (hf n).2) (exp_small hd D)

omit [Fintype A] [MeasurableSingletonClass A] [Nonempty A] in
theorem partial_cost {F : ℕ → Hilbert p} (hd : 0 < d) (hD : 0 ≤ D) (hk : 0 < k)
    (hf : ∀ n : ℕ, NormLE p k (D*exp (-(d*n))) (F n)) (n : ℕ) :
    NormLE p k (seriesCost d D) (∑ i ∈ range n, F i) := by
  refine (norm_finset (range n) hk (fun i _ => hf i)).mono ?_
  have he : exp (-d) < 1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos hd)
  have hs := summable_geometric_of_lt_one (Real.exp_pos _).le he
  have ht := hs.sum_le_tsum (range n) (fun _ _ => by positivity)
  rw [tsum_geometric_of_lt_one (Real.exp_pos _).le he] at ht
  have h (i : ℕ) : exp (-(d*i)) = exp (-d)^i := by
    rw [← Real.exp_natCast_mul]
    congr 1
    ring
  simp_rw [h]
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left ht hD

theorem fixed_sum (x : Base β K p) (h : V = x.step V + Z) (n : ℕ) :
    V = (x.step^n) V + ∑ i ∈ range n, (x.step^i) Z := by
  induction n with
  | zero => simp
  | succ n ih =>
    have he := congrArg (x.step^n) h
    rw [map_add,← mul_apply_eq_comp,← pow_succ] at he
    refine ih.trans ?_
    rw [he,sum_range_succ,add_assoc,add_comm ((x.step^n) Z)]

end

/-! At a finite depth combine both low parts inside the same band.
Only the remainder from the initial vector is discarded. -/

section

theorem Band.low_sum (g : Band x k a c C) (hk : 2 ≤ k) (hC : 0 ≤ C)
    (hv : ‖V‖ ≤ D) (hr : ‖X‖ ≤ B) (hw : W ∈ g.space) (hz : NormLE p k E Z)
    (h : V-X = W+Z) : NormLE p k (C*(D+B+E)+E) (V-X) := by
  have hh : ‖W‖ ≤ D+B+E := by
    rw [show W = V-X-Z by rw [h,add_sub_cancel_right]]
    exact (norm_sub_le ..).trans (add_le_add ((norm_sub_le ..).trans (add_le_add hv hr))
      ((two_le hk hz.1).trans hz.2))
  rw [h]
  exact (NormLE.mono (g.smooth W hw).whole (mul_le_mul_of_nonneg_left hh hC)).add hz (by omega)

theorem Band.partial (g : Band x k a c C) (hk : 2 ≤ k) (hC : 0 ≤ C)
    (hv : ‖V‖ ≤ D) (he : V = x.step V + Z) (n : ℕ)
    (hw : W ∈ g.space) (hr : ‖(x.step^n) V - W‖ ≤ B)
    {U : ℕ → Hilbert p} (hu : ∀ i, U i ∈ g.space)
    (hz : NormLE p k E (∑ i ∈ range n, ((x.step^i) Z - U i))) :
    NormLE p k (C*(D+B+E)+E) (V - ((x.step^n) V - W)) := by
  refine g.low_sum (W := W + ∑ i ∈ range n, U i) hk hC hv hr
    (g.space.add_mem hw (g.space.sum_mem (fun i _ => hu i))) hz ?_
  rw [sum_sub_distrib]
  calc
    _ = ((x.step^n) V + ∑ i ∈ range n, (x.step^i) Z) - ((x.step^n) V - W) :=
      congrArg (· - _) (fixed_sum x he n)
    _ = _ := by abel

end

/-! A finite second-order approximation identifies the original
stationary solution. A higher-order bound on those same approximants
then passes to that solution, without any choice of a new inverse. -/

section

variable {H : ℝ} {N : ℕ}

def raised (c C H D : ℝ) :=
  C*(D+H*D+seriesCost (c/2) (H*D)) + seriesCost (c/2) (H*D)

theorem raised_nonneg (hc : 0 < c) (hC : 0 ≤ C) (hH : 0 ≤ H) (hD : 0 ≤ D) :
    0 ≤ raised c C H D := by
  have hs := seriesCost_nonneg (half_pos hc) (mul_nonneg hH hD)
  unfold raised
  positivity

theorem Band.raise (g : Band x k a c C) (hk : 2 ≤ k) (hc : 0 < c) (hC : 0 ≤ C)
    (hd : 0 < d) (hH : 0 ≤ H) (hs : Cut m a c C d H N)
    (hv : Admitted x V) (hz : Admitted x Z) (he : V = x.step V + Z)
    (ht : Slim x.strict 8 d D V) (hu : Slim x.strict (4*k) d D Z) :
    NormLE p k (raised c C H D) V := by
  have hD := ht.nonneg
  choose W hw hW using g.second.extend hs hd le_rfl hv ht
  choose U hh hU using g.high.extend hs hd hk hz hu
  have hm := norm_decay (F := fun n => (x.step^n) V - W n) (D := H*D)
    (half_pos hc) le_rfl (fun n => by rw [mul_right_comm]; exact hW n)
  have hn : Tendsto (fun n => V - ((x.step^n) V - W n)) atTop (𝓝 V) := by
    simpa only [sub_zero] using hm.const_sub V
  refine limit_moment (raised_nonneg hc hC hH hD) hn (.of_forall fun n => ?_)
  refine g.partial hk hC ((two_le (by decide : 2 ≤ 8) ht.whole.1).trans ht.whole.2)
    he n (hw n) ?_ hh ?_
  · refine ((two_le le_rfl (hW n).1).trans (hW n).2).trans ?_
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hH
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg (half_pos hc).le (Nat.cast_nonneg _))))) hD
  exact partial_cost (F := fun i => (x.step^i) Z - U i) (half_pos hc) (mul_nonneg hH hD)
    (by omega) (fun i => by rw [mul_right_comm]; exact hU i) n

end

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spectrum
end
