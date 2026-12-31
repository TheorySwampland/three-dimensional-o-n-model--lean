module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Passage.Moments
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Tier.Projection
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Quadratic.Summable
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Positivity

/-! The projection at a layer only depends on the action on letters.
In particular it can be evaluated using either neighboring channel. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Passage

open Filter Finset MeasureTheory Reference Carrier
open Meet.Reading (Hilbert)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Recovery.Letter.Restart.Symmetry (Group3)
open Carrier.Tier (average Symmetric Respects Slim)
open Carrier.Feedback (summed)
open Real (exp)
open scoped Classical Topology

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] {m k : ℕ}
    {K : Channel (width m) A} {β : Group3 →* Equiv.Perm A} {p : Letters A}
    {hp : Trace.Strict p} {V X W Z : Hilbert p} {d D e E : ℝ}

section

theorem project_same {m' : ℕ} {L : Channel (width m') A} (hs : Symmetric β p)
    (hK : Respects β K) (hL : Respects β L) :
    hs.projection hK = hs.projection hL := by
  refine ContinuousLinearMap.ext fun V => ?_
  rw [hs.project hK,hs.project hL]
  refine congrArg ((Fintype.card Group3:ℝ)⁻¹ • ·) (sum_congr rfl fun a _ => ?_)
  exact Lp.ext (((hs.action hK).operator_ae a⁻¹ V).trans
    ((hs.action hL).operator_ae a⁻¹ V).symm)

theorem project_invariant (hs : Symmetric β p) (hK : Respects β K) (a : Group3) (V : Hilbert p) :
    (hs.action hK).operator a (hs.projection hK V) = hs.projection hK V := by
  rw [hs.project,map_smul,map_sum]
  refine congrArg ((Fintype.card Group3:ℝ)⁻¹ • ·)
    (Fintype.sum_equiv (Equiv.mulRight a⁻¹) _ _ fun u => ?_)
  rw [← (hs.action hK).operator_mul]
  simp

theorem project_twice (hs : Symmetric β p) (hK : Respects β K) (V : Hilbert p) :
    hs.projection hK (hs.projection hK V) = hs.projection hK V := by
  have hn : (Fintype.card Group3:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [hs.project hK (hs.projection hK V)]
  simp_rw [project_invariant]
  rw [sum_const,card_univ,← Nat.cast_smul_eq_nsmul ℝ,inv_smul_smul₀ hn]

theorem recycle_eq (hs : Symmetric β p) (hK : Respects β K) (hk : 2 ≤ k) (hd : 0 < d)
    (hv : Slim hp k d D V) :
    recycle β hp V = hs.projection hK V := by
  have hf := (hv.decays (by omega) hd).mono (by omega : 2*1 ≤ k) le_rfl le_rfl
  unfold recycle
  rw [← hs.project_summed hK hp (k := 1) le_rfl (half_pos hd) hf,
    Contact.summed_canon hp (k := 1) le_rfl (half_pos hd) hf]

def projectedCost (d D : ℝ) := 2*(D*exp d*(1-exp (-(d/2)))⁻¹)

theorem project_slim (hs : Symmetric β p) (hK : Respects β K) (hk : 2 ≤ k) (hd : 0 < d)
    (hv : Slim hp k d D V) :
    Slim hp k (d/2) (projectedCost d D) (hs.projection hK V) := by
  rw [← recycle_eq hs hK hk hd hv]
  exact Balance.slim_layers hp hk (half_pos hd)
    (hs.average_decays hp (by omega) (hv.decays (by omega) hd))

end

/-! Add back the part of the source removed by group averaging.
This step applies on the moving laws as well as at the fixed point. -/

section

def restoreRate (d e : ℝ) := min d (e/2)

def restoreCost (D e E : ℝ) := D + (E + projectedCost e E)

theorem restoreRate_pos (hd : 0 < d) (he : 0 < e) : 0 < restoreRate d e :=
  lt_min hd (half_pos he)

theorem restoreCost_pos (hD : 0 < D) (he : 0 < e) (hE : 0 ≤ E) :
    0 < restoreCost D e E := by
  have hh : 0 < 1-exp (-(e/2)) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos (half_pos he)))
  unfold restoreCost projectedCost
  positivity

def restore (hs : Symmetric β p) (hK : Respects β K) (V Z : Hilbert p) :=
  V + (Z - hs.projection hK Z)

theorem restore_slim (hs : Symmetric β p) (hK : Respects β K) (hk : 2 ≤ k)
    (he : 0 < e) (hv : Slim hp k d D V) (hz : Slim hp k e E Z) :
    Slim hp k (restoreRate d e) (restoreCost D e E) (restore hs hK V Z) := by
  have hk' : 1 ≤ k := by omega
  rw [restore,sub_eq_add_neg]
  exact (hv.mono (min_le_left _ _) le_rfl).add hk'
    (((hz.mono (half_le_self he.le) le_rfl).add hk'
      ((project_slim hs hK hk he hz).neg hk')).mono (min_le_right _ _) le_rfl)

theorem restore_project (hs : Symmetric β p) (hK : Respects β K)
    (hv : hs.projection hK V = V) (Z : Hilbert p) :
    hs.projection hK (restore hs hK V Z) = V := by
  rw [restore,map_add,map_sub,hv,project_twice,sub_self,add_zero]

theorem restore_update (hs : Symmetric β p) (hK : Respects β K)
    (hv : V = X + hs.projection hK Z) :
    restore hs hK V Z = X + Z := by
  rw [restore,hv]
  abel

end

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Passage
end
