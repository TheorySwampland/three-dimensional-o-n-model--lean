module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Panel.Erase
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Panel.Lower

/-! Add one further bridge without changing the limiting reading. The upper bound is the full mixed window; the lower bound has only cleared time moments and vacuum deficits. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Panel

open MeasureTheory Filter Set
open scoped ENNReal Topology
variable {J : Type} [Fintype J] [DecidableEq J]
  {ι : Type} {f : Filter ι} {U : Ultrafilter ι} {A : ι → Trial J}

namespace Trial
variable (A : Trial J)

theorem joint_sum (S : Finset J) (k : ℕ) :
    A.joint k S 1 = ∑ U ∈ S.powerset,
      (A.moment k U * A.read (S \ U) 1 - A.remainder k U (S \ U)) := by
  let : Nonempty ↥A.box := ⟨⟨0,A.inside⟩⟩
  rw [joint,mixed_formula _ A.ordinary]
  exact Finset.sum_congr rfl fun U _ => A.remainder_eq _ _ _

/-- The loss from an extra bridge is a finite sum of cleared time errors and vacuum deficits. -/
theorem extra_loss (k : ℕ) (S : Finset J) :
    A.joint 1 S 1 - A.extra k S ≤ ∑ U ∈ S.powerset,
      ((A.moment 1 U - A.cleared k U) * A.read (S \ U) 1 -
        A.remainder 1 U (S \ U) + A.remainder (k+1) U (S \ U)) := by
  rw [A.joint_sum]
  refine (sub_le_sub_left (A.portion_lower k S) _).trans_eq ?_
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun U _ => by ring
end Trial

theorem Sequence.add_tendsto (h : Sequence A U) (k : ℕ) (S : Finset J) :
    Tendsto (fun i => (A i).joint 1 S 1 - (A i).extra k S) U (𝓝 0) := by
  have hc (T : Finset J) :
      Tendsto (fun i => (A i).moment 1 T - (A i).cleared k T) U (𝓝 0) := by
    obtain ⟨C,hC⟩ := h.time_bound 1 (T.card*2)
    have hp : Tendsto (fun i => 1 - (A i).power (1+k)) U (𝓝 0) := by
      simpa only [Pi.one_apply,sub_self] using
        (tendsto_pi_nhds.mp h.masses (1+k)).const_sub 1
    exact tiny_product hC hp fun i => (A i).cleared_error k T
  have hs : Tendsto (fun i => ∑ T ∈ S.powerset,
      (((A i).moment 1 T - (A i).cleared k T) * (A i).read (S \ T) 1 -
        (A i).remainder 1 T (S \ T) + (A i).remainder (k+1) T (S \ T))) U (𝓝 0) := by
    rw [show (0:ℝ) = ∑ T ∈ S.powerset, (0:ℝ) from (Finset.sum_const_zero).symm]
    refine tendsto_finsetSum _ fun T _ => ?_
    obtain ⟨B,hB⟩ := h.vacuum_limit (S \ T)
    simpa only [zero_mul,sub_zero,add_zero] using
      (((hc T).mul hB).sub (h.discard (h.preserve _) 1 T)).add
        (h.discard (h.preserve _) (k+1) T)
  exact squeeze_zero (fun i => sub_nonneg.mpr ((A i).extra_bound k S))
    (fun i => (A i).extra_loss k S) hs

/-- Any fixed number of ordinary chains leaves the reading of one further chain unchanged. -/
theorem Sequence.add (h : Sequence A f) (k : ℕ) (S : Finset J) :
    Tendsto (fun i => (A i).joint 1 S 1 - (A i).extra k S) f (𝓝 0) :=
  (tendsto_iff_ultrafilter _ _ _).mpr fun _ hU => (h.mono hU).add_tendsto k S

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Panel
end
