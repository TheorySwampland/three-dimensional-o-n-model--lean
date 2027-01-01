module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Shuffle.Reprice
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed.Discounted

/-! Price changes on one registration row commute with signed sums and the mark discount. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed.Bare

open MeasureTheory Network Network.Flow
open Letter.Period.Magnetic (N)
open Acceleration.Start (damp damp_bound measurable_damp width width_step width_lower
  width_upper width_zero drop Source Channel)
open Acceleration.Support (Fiber Space)
open scoped Classical
variable {κ : Type} {F : Frame κ} {u r B : ℝ} {X : Finset Site}
    {η θ a b : Wide} {l k m n : ℕ}
    (D : Bare F u r X η θ B)
open Acceleration.Start.Local (Row)
open Slot (price_pos)
variable {w : Fiber F u r X} {P : Wide → N (Site × Fiber F u r X)}
    {C : ℝ}

def Balance (w : Fiber F u r X) (P : Wide → N (Site × Fiber F u r X)) :=
  ∀ a b : Wide, ∀ h : a.val ≤ b.val, reprice F u r X Site h (P b) =
    damp F (b.val-a.val) w.val • P a

theorem Balance.add {Q : Wide → N (Site × Fiber F u r X)}
    (hp : Balance w P) (hq : Balance w Q) : Balance w (fun a => P a + Q a) := by
  intro a b h
  rw [map_add,hp a b h,hq a b h,smul_add]

theorem Balance.sum {ι : Type} (s : Finset ι) (R : Wide → ι → N (Site × Fiber F u r X))
    (hr : ∀ i ∈ s, Balance w (fun a => R a i)) :
    Balance w (fun a => ∑ i ∈ s, R a i) := by
  intro a b h
  rw [map_sum,Finset.smul_sum]
  exact Finset.sum_congr rfl fun i hi => hr i hi a b h

theorem Balance.rows {ι : Type} [Countable ι] {c : ι → ℝ}
    (R : Wide → ∀ i, Row F u r X (c i)) (hs : HasSum c C)
    (hr : ∀ i, Balance w (fun a => (R a i).run w)) :
    Balance w (fun a => (Row.sum (R a) hs).run w) := by
  intro a b h
  simp only [Row.sum]
  rw [(reprice F u r X Site h).map_tsum (Row.summable (R b) hs w),← (Row.summable (R a) hs w).tsum_const_smul]
  exact tsum_congr fun i => hr i a b h

theorem Balance.reduce {c : ℝ} (hp : Balance w P) (hc : 1 ≤ c) (n : ℕ) :
    Balance w (fun a => Row.reduce hc n (P a)) := by
  intro a b h
  rw [← map_smul,← hp a b h]
  apply N.ext
  intro f
  simp only [reprice,Row.reduce,N.eval_push]
  refine congrArg (N.eval _ (P b)) (Table.ext fun z => ?_)
  simp only [N.pull_apply,id_eq]
  rw [mul_left_comm]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed.Bare
end
