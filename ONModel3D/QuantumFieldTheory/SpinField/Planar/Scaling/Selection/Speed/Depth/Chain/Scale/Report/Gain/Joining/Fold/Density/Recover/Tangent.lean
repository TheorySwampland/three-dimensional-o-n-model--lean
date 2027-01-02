module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Tangent
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Panel.Signed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Adjacent.Derivative
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Perturb.Unit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Terminal.Read

/-! On a cylinder, differentiating one coefficient higher is the prescribed interpolation slope evaluated on precisely the lifted real test. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Recover

open Filter Finset Reference Actual Actual.Ancestor
open PowerSeries (coeff)
open WordJet (Direction)
open Meet.Reading (project positive)
open Recovery.Letter (Word)
open Actual.Jet (Laws)
open Actual.Ancestor.Advance (panel_read)
open Chain.Scale.Report.Gain.Carrier.Balance (crop move_inside)
open scoped Classical

variable {A X : Type} [Fintype A] [Nonempty A] [TopologicalSpace A] [DiscreteTopology A]
    [MeasurableSpace A] [BorelSpace A] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {q : ℕ → ℕ → Letters A} {κ : ℝ} {S : ℕ → ℕ} {n H N j k : ℕ} {E : Finset Site}
    (hκ : 0 < κ) (hq : ∀ s i, Lower (q s i) κ) (F T : Laws A X S)
    (s : ℕ) (x : X) (i : ℕ)
local notation "read" => panel_read hκ hq F s x i
local notation "C₀" => PowerSeries.C

variable {p : Letters A} {u : Row (Test.tests A) X}
    (Q : Meet.Reading.Sample (Test.tests A) p)
    (hd : Lag.Panel.Displays u (Jet.row (fun _ => i) F s) (k+1))

local notation "U" => Lag.Panel.localWords Q.law u

open Actual.Update.Power (Form extract)
open Fold.Potential.Perturb (differential)
variable [FiniteDimensional ℝ X]

set_option maxHeartbeats 850000 in
include hd in
theorem tangent_value (hF : Form (k+1) (fun a => F s a k i))
    (hs : E ⊆ box n) (hn : n ≤ S s) (f : (↥E → A) → ℝ) (j : ℕ) (y : X) :
    coeff k (tangent (Profile.test U 0 (-(j:ℤ)) f) x y) =
      differential F y s x k i (Reverse.lift hn (f ∘ project hs)) := by
  let L : Reverse.Row A (S s) →ₗ[ℝ] ℝ :=
    { toFun := fun z => z (Reverse.lift hn (f ∘ project hs))
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have he : (fun a => coeff (k+1) (Profile.test U 0 (-(j:ℤ)) f a)) =
      fun a => L (F s a k i) := by
    funext a
    have htest : Profile.test U 0 (-(j:ℤ)) f a =
        Lag.read U 0 j a (fun z => C₀ (f z)) := by
      simp only [Lag.read,Profile.test,mul_comm (C₀ _)]
    rw [htest,hd.real_read Q a f hs hn j (k+1) le_rfl,Advance.weighted_real]
    rfl
  rw [tangent_coeff,he,← Potential.Adjacent.slope_apply (Module.finBasis ℝ X) (hF.map L)]
  change Potential.Perturb.slope (k+1) (fun a => L (F s a k i)) x y =
    L (Potential.Perturb.slope (k+1) (fun a => F s a k i) x y)
  simp only [Potential.Perturb.slope,extract,map_sum,map_smul]

omit [Nonempty A] [TopologicalSpace A] [DiscreteTopology A] [MeasurableSpace A] [BorelSpace A]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X] in
theorem signed_value (hs : E ⊆ box n) (hn : n ≤ S s) (f : (↥E → A) → ℝ) (k : ℕ) :
    coeff k (Backward.signed_read T s x i hn (fun a => C₀ (f (project hs a)))) =
      T s x k i (Reverse.lift hn (f ∘ project hs)) :=
  Backward.signed_coeff _ _ _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Recover
end
