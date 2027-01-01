module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas.Original.Coefficient

/-! Independence of the extension off the unmarked subspace.
At each total order one may use a different width schedule and
therefore a different table extension. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas

open Network Network.Flow Letter.Period.Magnetic
open Critical (Spacing)
open QFTInfra.Foundation (Point radius)
open Metric MeasureTheory Finset
open scoped Classical

namespace Original

open Network.Flow.Slot (Local)
open Network.Eliminate (low)
open Calibration.High (Supply)
open Equator.Rigid (normalizedKernel)

variable {κ : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {Q : FieldLaw 2} {Δ p d u : ℝ} {η : Wide}
    [FiniteDimensional ℝ (low Q Δ p)] (X : Supply κ Q Δ p d u η)
    (s : Resolution) (m : ℕ) (S : Finset (Fin (s.count m)))

local notation "K" => normalizedKernel Q

open Equator.Rigid (normalizedLaw)
open Column (Kit Selected)
variable (sp : Spectrum Q Δ) (hη : 0 < η.val)
    {t : Column.Kit X.F u Δ η} (c : Selected X t) (x : Fin (s.count m) → low Q Δ p)

theorem unmarked (φ : Mark.Space ℝ →ₗ[ℝ] ℝ)
    (ha : Mark.Agrees φ K Δ) (hs : Mark.Similar φ)
    (T : Table.Map (S → Local X.F u)) (h : Selected.Represents s m S φ T) :
    N.eval _ (Experiment.product (fun i : S => c.injection Δ (x i))) T =
      contribution X s m sp hη c x S := by
  rw [contribution]
  have he := Mobius.Table.symmetric sp.system.geometry.conformal
  exact (c.observed s sp.system.normalized m S φ T ha he hs h sp.system.regular
    sp.system.moments x).trans (c.observed s sp.system.normalized m S φ _
    ha he hs (represents X s m S sp hη φ ha) sp.system.regular sp.system.moments x).symm

include hη in
theorem unmarked_sum (φ : Mark.Space ℝ →ₗ[ℝ] ℝ)
    (ha : Mark.Agrees φ K Δ) (hs : Mark.Similar φ)
    (T : ℕ → ∀ S : Finset (Fin (s.count m)), Table.Map (S → Local X.F u))
    (h : ∀ S, Selected.Represents s m S φ (T S.card S)) :
    HasSum (fun n => ∑ S ∈ powersetCard n (univ : Finset (Fin (s.count m))),
      N.eval _ (Experiment.product (fun i : S => c.injection Δ (x i))) (T n S))
      (((c.instrument s sp.system.normalized).grid m).polynomial (normalizedLaw Q)
        (c.coordinates s m x)) := by
  have h₀ := sums X s m sp hη c x 1
  simp only [one_pow,one_mul,one_smul,coefficient] at h₀
  refine h₀.congr_fun fun n => sum_congr rfl fun S hS => ?_
  rw [← (mem_powersetCard.mp hS).2]
  exact (unmarked X s m S sp hη c x φ ha hs _ (h S))

end Original

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas
end
