module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Circle.Solve
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Circle.Marked

/-! Both sides retain the same observation at each intermediate
time. The zero signal is omitted in the feedback sum. -/


@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Circle

open Critical Network Network.Flow Network.Flow.Slot Filter
open scoped Topology Ring

open Letter.Period.Magnetic Letter.Period.Magnetic.Recovery
open Letter.Period.Magnetic.Recovery.Local.Link (Sheet trace)
open UniqueCFT.Rigidity.Arc (Jet RealJet QuotientRing)
open scoped Classical

open Network.Eliminate (low)
open Network.Flow.Joint.Change (exterior exterior_analytic)

variable {Q : FieldLaw 2} {Δ p d u : ℝ} [FiniteDimensional ℝ (low Q Δ p)]
    {κ : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {η : Wide} (X : Supply κ Q Δ p d u η)


variable {ι : Type} [Fintype ι] [DecidableEq ι] {n M : ℕ}
    {f : ι → MvPowerSeries ι ℝ}
    {hn : n ≤ M} {ψ : QuotientRing ι f M →ₐ[ℝ] RealJet n}
    {x : (ι → ℝ) → Table.Map X.F.Tone}
    (S : Sheet hn ψ X.h X.o x)

set_option maxHeartbeats 1600000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 220000

local notation "E" => Mass X.F u
local notation "V" => (κ → ℝ)
local notation "J" => Jet ℂ n

theorem iterate_state (hx : x 0 = X.base) (hr : S.rate = X.m.a)
    (w : Slot.Local X.F u) (k : ℕ) :
    let B := S.chain.weighted (algebraMap ℝ J (X.m.a*X.F.ratio.val^3))
    Track S (fun z => renewal (fun j => X.m.a • X.h.advance j) (X.c.column η)
      (X.gram (x z))⁻¹ʳ (exterior X.F X.h X.o (x z)) k (point η w))
      ((B.T^k) (S.active w)) := by
  intro B
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    cases k with
    | zero =>
      simp only [renewal,pow_zero,one_apply_eq_self]
      exact Track.point S w
    | succ k =>
      simp only [renewal,_root_.add_apply,_root_.sum_apply,ContinuousLinearMap.comp_apply]
      rw [B.unfold_step]
      refine Track.add ?_ (Track.sum _ fun j hj => ?_)
      · have hb := (Track.point S w).marked k
        rw [hr] at hb
        exact hb
      · have hb := (feedback_state X S hx (ih (k-j) (by omega))).marked j
        rw [hr] at hb
        obtain ⟨m,hm⟩ := Nat.exists_eq_succ_of_ne_zero
          (Nat.sub_pos_of_lt (Finset.mem_range.mp hj)).ne'
        rw [hm,Mark.Chain.signal]
        rw [hm] at hb
        exact hb


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Circle
end
