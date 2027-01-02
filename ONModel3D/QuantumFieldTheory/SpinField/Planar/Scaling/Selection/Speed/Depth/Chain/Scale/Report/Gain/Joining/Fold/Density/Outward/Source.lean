module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Outward.Place
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Outward.Restrict
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange.Projection.Forecast
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange.Lift.Reference
import Mathlib.Tactic.Positivity

/-! Scale the true point record by its measured reciprocal and project only the report to the working domain. The cap of the raw point and the cap of the final observation remain distinct. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Outward

open Critical Finset Real Reference TreeJet WordJet PowerSeries
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Recovery.Letter.Restart.Symmetry (Group3)
open Equator.Window.Ramp.Budget.Plan.Scale (State leg leg_pos)
open Relay.Positive (Pull)
open Expense (pointKernel)
open scoped Classical

variable {A X : Type} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [NormedAddCommGroup X] [NormedSpace ℝ X] {U : ℤ → Expansion ℕ A X}
    {β : Group3 →* Equiv.Perm A} {m c j d L s k : ℕ} {K : Channel (width m) A}
    {ν : State} {ε r Z H B η D : ℝ} {p : Site} {x : X}
    {w : Expense.Price ν m ε} {hc : Meet.Mixing.Interior K}
    {mark : Fin 2 → A → ℝ} {v : Direction}

local notation "n₀" => 2*c*j
local notation "S₀" => Relay.Layout.domain m (c*j)
local notation "Z₀" => box (Survey.extentBox m (2*c*j))
local notation "D₀" => TreeJet.Layout.outer m (2*c*j) (d/16) p

set_option maxHeartbeats 2000000 in
theorem source (a : Place m c j d p) (hb : Baseline U s (-(j:ℤ)))
    (hu : Consistent U s (-(j:ℤ)))
    (hs : Expense.Stage w hc β n₀ k L r (exp (-(D+10)*((2*c*j:ℕ):ℝ)))
      (table hb Z₀ x))
    (hl : w.Late n₀ Z) (hm : Expense.Marked β mark)
    (hz : 0 ≤ Z) (hZ : ∀ i z, |mark i z| ≤ Z) (hr : 0 ≤ r)
    (hp : testNorm k r v * Z ≤ H)
    (hq : testNorm k r v *
      (exp (2*ε*((2*c*j:ℕ):ℝ)) * leg ν (d/16*width L) / leg ν L) ≤ B)
    (hB : B ≤ H) (he : testNorm k r v * exp (-D*((2*c*j:ℕ):ℝ)) ≤ η)
    (i : Fin 2) :
    ∃ g, Prediction (table hb S₀ x) k r ↑D₀ (Entry.sample K _ (a.single hc).within)
      (fun z => Exchange.Lift.read mark v i (z ⟨p,a.point⟩)) g H η ∧
      ∀ o, testNorm k r (g o) ≤ B := by
  let y : ↥Z₀ := ⟨p,a.position.point⟩
  let z : ↥S₀ := ⟨p,a.point⟩
  have h₀ := Expense.Input.point hc β (p := p) (y := y)
    (by change ‖p-p‖ ≤ _; rw [sub_self,norm_zero]; positivity)
  have h₁ (i u) : testNorm k r (C (mark i u)) ≤ Z := by
    simpa only [testNorm,radius_C,realNorm_eq] using hZ i u
  obtain ⟨f,hf⟩ := hs.forecast hl a.position h₀ (hm.source k) hz h₁
  have hv : (pointKernel A y).Uses ↑D₀ :=
    (Expense.point_uses A y).mono (Set.singleton_subset_iff.mpr a.center)
  have hG : 0 ≤ exp (2*ε*((2*c*j:ℕ):ℝ)) * leg ν (d/16*width L) / leg ν L :=
    div_nonneg (mul_nonneg (exp_pos _).le (leg_pos w.growth.free _).le) (leg_pos w.growth.free _).le
  have h := Exchange.Projection.arm hf (exp_pos _).le hv hz hG h₁ hr le_rfl hp hq hB he le_rfl i
  refine ⟨_,?_,h.bound⟩
  have hv' : (pointKernel A z).Uses ↑D₀ :=
    (Expense.point_uses A z).mono (Set.singleton_subset_iff.mpr a.center)
  have hv₀ : Pull a.domain_subset (pointKernel A z) (pointKernel A y) :=
    Pull.point _ _ _ _ _
  have ht : Pull a.domain_subset (Entry.sample K _ (a.single hc).within) (a.position.read hc) :=
    Pull.sample _ _ _ _ _
  have hR := restrict_prediction hb hu hv₀ ht hv' (a.single hc).bundle.uses
    (Exchange.Axis.bound (h₁ i) hp) (fun o => (h.bound o).trans hB) h.weak
  rw [show report (pointKernel A z) (Exchange.Axis.scaled (fun u => C (mark i u)) v) =
    (fun b => Exchange.Lift.read mark v i (b z)) from funext (Expense.point_report _ _)] at hR
  exact hR

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Outward
end
