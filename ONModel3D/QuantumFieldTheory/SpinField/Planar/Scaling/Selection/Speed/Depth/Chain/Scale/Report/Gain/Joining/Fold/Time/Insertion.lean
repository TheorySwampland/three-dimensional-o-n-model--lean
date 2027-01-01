module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Time.Slot
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Density
import Mathlib.Analysis.SpecialFunctions.Log.Base

@[expose] public section
noncomputable section

/-! The phase of a newly placed sphere is the integer octave of
its actual radius. A marked chain changes it by exactly the
long-period index, even when the outer radius lies between powers. -/

namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Time

open Filter Network
open scoped Topology

variable {k : ℕ} {τ : ℝ}

open Network.Flow (Wide Frame Symbol)
open MeasureTheory

variable {P Q : Type*} [MeasurableSpace P] [MeasurableSpace Q]
    {κ : Type*} {F : Frame κ} {o : F.Tables}

open Critical (Spacing)
open Network.Flow (Sphere dial resize)

variable {r : ℕ}

def phase (F : Frame κ) (p : Frame.Place r) : ℤ := F.octave p.2.1.2.val

theorem measurable_phase (F : Frame κ) (r : ℕ) : Measurable (phase (r := r) F) :=
  F.measurable_octave.comp (measurable_subtypeVal.comp (measurable_snd.comp
    (measurable_fst.comp measurable_snd)))

theorem octave_scale (F : Frame κ) (u : ℤ) (x : Spacing) :
    F.octave (F.period^u * x.val) = u + F.octave x.val := by
  have hu : Real.logb F.period (F.period ^ u) = u := by
    rw [← Real.rpow_intCast,Real.logb_rpow F.period_pos F.period_gt.ne']
  rw [Frame.octave,Real.logb_mul (zpow_pos F.period_pos u).ne' x.property.ne',hu,
    Int.floor_intCast_add,Frame.octave]

theorem inner_phase (F : Frame κ) (q : Sphere) (j : ℕ) :
    F.octave (resize (dial F.ratio (-(j+1:ℤ))) q).2.val =
      index F.long (F.octave q.2.val) j := by
  have hu : F.ratio.val ^ (-(j+1:ℤ)) = F.period ^ (-((F.long*(j+1):ℕ):ℤ)) := by
    rw [zpow_neg,zpow_neg,zpow_natCast,pow_mul]
    rw [← Nat.cast_one (R := ℤ),← Nat.cast_add,zpow_natCast]
    rfl
  change F.octave (F.ratio.val^(-(j+1:ℤ)) * q.2.val) = _
  rw [hu,octave_scale,index,sub_eq_add_neg,add_comm]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Time

/-! An actual insertion keeps the connected arm and the vacuum
subtraction at the same integer time. The two terms therefore
receive exactly the same period multiplier. -/

namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Time

open Filter Network
open scoped Topology

variable {k : ℕ} {τ : ℝ}

open Network.Flow (Wide Frame Symbol)
open MeasureTheory

variable {P Q : Type*} [MeasurableSpace P] [MeasurableSpace Q]
    {κ : Type*} {F : Frame κ} {o : F.Tables}

variable {r : ℕ} (S : F.Quantity o (Fin F.ends.count × Fin r)) (hS : S.weight = Flow.Weight.one)

def openedArm : F.Quantity o (Frame.Place r × ℕ) :=
  Symbol.sum (fun q : Fin F.ends.count × Bool => (F.grown q.1 q.2).weigh
      (S.pull (fun p : Frame.Place r × ℕ => (q.1,p.1.2.2)) (measurable_const.prodMk
        (measurable_snd.comp (measurable_snd.comp measurable_fst)))) (Symbol.pull_one hS _ _))
      ((F.placed r).pull Prod.fst measurable_fst)
      (by rintro ⟨w,k⟩; cases k <;> rfl)

def insertion (hτ : τ ∈ Set.Ioo (0:ℝ) 1) (hk : (1/2:ℝ) ≤ τ ^ F.long) :
    Timed F τ (cost τ (phase (r := r) F)) (F.insert S hS) :=
  timedHalf (openedArm S hS) (F.placed r) rfl hτ hk (measurable_phase F r)

theorem insertion_read (hτ : τ ∈ Set.Ioo (0:ℝ) 1) (hk : (1/2:ℝ) ≤ τ ^ F.long)
    (T : F.Tables) (u : Wide) (p : Frame.Place r) (j : ℕ) :
    let n := F.octave (Flow.resize (Flow.dial F.ratio (-(j+1:ℤ))) p.2.1).2.val
    τ^n.natAbs * cost τ (phase F) p * (insertion S hS hτ hk).map T (u,n,p) =
      (1/2:ℝ)^j * (openedArm S hS).map T (u,p,j) := by
  intro n
  change τ^n.natAbs * (τ^(phase F p).natAbs)⁻¹ *
    (price F.long τ (phase F p) n * (openedArm S hS).map T (u,p,back F.long (phase F p) n)) = _
  have he : n = index F.long (phase F p) j := inner_phase F _ _
  rw [he,price,back_index F.long_pos (phase F p) j,ite_eq_left rfl]
  exact recover_factor hτ.1 _ _ _ _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Time

end
