module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Edge.Coarse.Representation
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Edge.Coarse.Vary
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! Pass to the actual matrix on a fixed set of digits. The
limiting matrix is retained together with its finite norm bound. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Edge

open Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Equator.Loop.Time Equator.Loop.Time.Light
open Equator.Plane (Bit data block layer block_mono)
open Equator.Plane.Bridge (Config Row hit)
open Length (Band)
open NonGaussian (betaChi)
open UniqueCFT.Entropy
open scoped Topology InnerProductSpace

open Metric
open Light.Edge.Coarse (act row_limit norm_act_sub)
open scoped Matrix.Norms.L2Operator

variable (β : Band)

structure DigitAction (s : Finset Bit) (M : Matrix (Row s) (Row s) ℂ) where
  op : Whole β →L[ℂ] Whole β
  bound : ‖op‖ ≤ ‖M‖
  strong : ∀ (l : Filter ℕ) (x : Whole β),
    Tendsto (fun p => ‖act s M p (restrict β p x) - restrict β p (op x)‖) (mesh l) (𝓝 0)

set_option maxHeartbeats 1200000 in
theorem digitAction_exists (s : Finset Bit) (M : Matrix (Row s) (Row s) ℂ) :
    Nonempty (DigitAction β s M) := by
  obtain ⟨T,hT,hl⟩ := Coarse.representation β s M
  exact ⟨⟨T,hT,hl⟩⟩

def digitAction (s : Finset Bit) (M : Matrix (Row s) (Row s) ℂ) : DigitAction β s M :=
  Classical.choice (digitAction_exists β s M)

def digit (s : Finset Bit) (M : Matrix (Row s) (Row s) ℂ) :
    Whole β →L[ℂ] Whole β := (digitAction β s M).op

set_option maxHeartbeats 680000 in
theorem digit_bound (s : Finset Bit) (M : Matrix (Row s) (Row s) ℂ) :
    ‖digit β s M‖ ≤ ‖M‖ := by
  exact (digitAction β s M).bound

set_option maxHeartbeats 2000000 in
theorem digit_strong (s : Finset Bit) (M : Matrix (Row s) (Row s) ℂ) :
    ∀ (l : Filter ℕ) (x : Whole β),
    Tendsto (fun p => ‖Light.Edge.Coarse.act s M p (restrict β p x) -
      restrict β p (digit β s M x)‖) (mesh l) (𝓝 0) := by
  exact (digitAction β s M).strong

private theorem zero_op {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (T : H →L[ℂ] H) (h : ‖T‖ ≤ 0) : T = 0 := norm_le_zero_iff.mp h

theorem digit_zero (s : Finset Bit) : digit β s 0 = 0 := by
  have h := digit_bound β s 0
  rw [norm_zero] at h
  exact zero_op (H := Whole β) _ h

/-- Genuine fixed-depth operators at one spatial scale, with the norm
bound imposed on the finite matrix before taking any Hilbert limit. -/
def Fixed (B : Finset Sweep.Site) (K : ℝ) (T : Whole β →L[ℂ] Whole β) : Prop :=
  ∃ (d : ℕ) (M : Matrix (Row (block d B)) (Row (block d B)) ℂ),
    ‖M‖ ≤ K ∧ digit β (block d B) M = T

theorem Fixed.bound {B : Finset Sweep.Site} {K : ℝ}
    {T : Whole β →L[ℂ] Whole β} (h : Fixed β B K T) : ‖T‖ ≤ K := by
  obtain ⟨d,M,hM,rfl⟩ := h
  exact (digit_bound β (block d B) M).trans hM

theorem fixed_zero (B : Finset Sweep.Site) {K : ℝ} (hK : 0 ≤ K) :
    Fixed β B K 0 := ⟨0,0,by rwa [norm_zero],digit_zero β _⟩

namespace Coarse

variable {s : Finset Bit}

set_option maxHeartbeats 1800000 in
/-- On an ultrafilter row, varying bounded matrices on a fixed region
have a strong finite-wave limit and the same returned whole-plane limit. -/
theorem vary (i : ℕ) {W : Ultrafilter (ℕ × ℕ)}
    (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop)
    (M : ℕ × ℕ → Matrix (Row s) (Row s) ℂ) {C : ℝ} (hM : ∀ q, ‖M q‖ ≤ C) :
    ∃ N : Matrix (Row s) (Row s) ℂ, ‖N‖ ≤ C ∧
      ∀ x : Whole β,
        Tendsto (fun q => ‖act s (M q) (i,q) (restrict β (i,q) x) -
          restrict β (i,q) (digit β s N x)‖) W (𝓝 0) ∧
        Tendsto (fun q => (restrict β (i,q)).adjoint
          (act s (M q) (i,q) (restrict β (i,q) x))) W (𝓝 (digit β s N x)) := by
  have hm : closedBall (0 : Matrix (Row s) (Row s) ℂ) C ∈ W.map M :=
    Ultrafilter.mem_map.mpr (Filter.univ_mem' fun q => mem_closedBall_zero_iff.mpr (hM q))
  obtain ⟨N,hN,hlim⟩ := IsCompact.ultrafilter_le_nhds'
    (isCompact_closedBall (0 : Matrix (Row s) (Row s) ℂ) C) (W.map M) hm
  have hMN : Tendsto M W (𝓝 N) := hlim
  refine ⟨N,mem_closedBall_zero_iff.mp hN,fun x => ?_⟩
  have hrow := row_limit i hW
  have hfixed := (digit_strong β s N (pure i) x).comp hrow
  have herr : Tendsto (fun q => ‖M q - N‖ * ‖x‖) W (𝓝 0) := by
    simpa only [sub_self,norm_zero,zero_mul] using (hMN.sub (tendsto_const_nhds (x := N))).norm.mul
      (tendsto_const_nhds (x := ‖x‖))
  have ha : Tendsto (fun q => ‖act s (M q) (i,q) (restrict β (i,q) x) -
      restrict β (i,q) (digit β s N x)‖) W (𝓝 0) := by
    have hs := herr.add hfixed
    rw [zero_add] at hs
    refine squeeze_zero (fun _ => norm_nonneg _) (fun q => ?_) hs
    change ‖act s (M q) (i,q) (restrict β (i,q) x) - restrict β (i,q) (digit β s N x)‖ ≤
      ‖M q - N‖ * ‖x‖ + ‖act s N (i,q) (restrict β (i,q) x) -
        restrict β (i,q) (digit β s N x)‖
    refine (norm_sub_le_norm_sub_add_norm_sub _
      (act s N (i,q) (restrict β (i,q) x)) _).trans (add_le_add ?_ le_rfl)
    rw [← sub_apply]
    exact ((act s (M q) (i,q) - act s N (i,q)).le_opNorm _).trans
      (mul_le_mul (norm_act_sub s (M q) N (i,q)) (restrict_le (i,q) x)
        (norm_nonneg _) (norm_nonneg _))
  refine ⟨ha,tendsto_iff_norm_sub_tendsto_zero.mpr ?_⟩
  have hback := (tendsto_iff_norm_sub_tendsto_zero.mp (return_limit β (pure i) (digit β s N x))).comp hrow
  have hs := ha.add hback
  rw [zero_add] at hs
  refine squeeze_zero (fun _ => norm_nonneg _) (fun q => ?_) hs
  let P := restrict β (i,q)
  change ‖P.adjoint (act s (M q) (i,q) (P x)) - digit β s N x‖ ≤
    ‖act s (M q) (i,q) (P x) - P (digit β s N x)‖ + ‖P.adjoint (P (digit β s N x)) - digit β s N x‖
  refine (norm_sub_le_norm_sub_add_norm_sub _ (P.adjoint (P (digit β s N x))) _).trans (add_le_add ?_ le_rfl)
  rw [← map_sub]
  exact (P.adjoint.le_opNorm _).trans
    (mul_le_of_le_one_left (norm_nonneg _) (back_bound β (i,q)))

end Coarse

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Edge
end
