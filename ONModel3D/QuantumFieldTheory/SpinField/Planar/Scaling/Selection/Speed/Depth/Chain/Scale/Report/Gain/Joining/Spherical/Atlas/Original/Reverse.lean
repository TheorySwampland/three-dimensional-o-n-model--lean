module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas.Original.Unmarked
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Summation

/-! The reverse Taylor identity needs the physical table only
at the uncorrected order of each multiplicity. -/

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

open Acceleration.Start

variable {G H : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup H] [NormedSpace ℝ H]

include hη in
theorem reverse (φ : Mark.Space ℝ →ₗ[ℝ] ℝ)
    (ha : Mark.Agrees φ K Δ) (hs : Mark.Similar φ)
    (T : ℕ → ∀ S : Finset (Fin (s.count m)), Table.Map (S → Local X.F u))
    (hT : ∀ S, Selected.Represents s m S φ (T S.card S))
    {Y : ℕ → H} {f : H →L[ℝ] ℝ} {F : ℕ → H →L[ℝ] ℝ} {z : H} {r : ℝ}
    {R : ℕ → Operation G} {L : ℕ → ℕ → ℕ → G →ₗ[ℝ] ℝ}
    (P : ℕ → ℕ → ℕ → ℕ → G)
    (h : ∀ n, (R n).Paired n (L n))
    (hP : ∀ n, ∀ l ≤ n, ∀ k < n, ∀ j, P n l (k+1) j =
      ((j+1:ℕ):ℝ) • (R n).relax k (P n l k (j+1)) +
        ∑ i ∈ range (j+1), (R n).insert k i (P n l k (j-i)))
    (hY : HasSum Y z) (hF : HasSum (fun j => r^j • F j) f)
    (hz : Summable fun i => ‖Y i‖) (hf : Summable fun j => ‖r^j • F j‖)
    (he : ∀ n a, a ≤ n → F (n-a) (Y a) = weightedRead (L n) (P n) r a (n-a))
    (h₀ : ∀ n, L n 0 0 (P n n 0 0) = ∑ S ∈ powersetCard n (univ : Finset (Fin (s.count m))),
      N.eval _ (Experiment.product (fun i : S => c.injection Δ (x i))) (T n S)) :
    f z = ((c.instrument s sp.system.normalized).grid m).polynomial (normalizedLaw Q)
      (c.coordinates s m x) :=
  (summation P h hP hY hF hz hf he).unique
    ((unmarked_sum X s m sp hη c x φ ha hs T hT).congr_fun (fun n => h₀ n))

end Original

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas
end
