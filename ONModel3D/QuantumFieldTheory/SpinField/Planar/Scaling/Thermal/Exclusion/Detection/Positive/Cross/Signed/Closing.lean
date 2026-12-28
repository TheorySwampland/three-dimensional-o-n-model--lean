module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Cross.Signed.Magnetic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Plane
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior.Low

/-! The exterior estimates use the transpose of the same normalized
kernel. The labels at a fixed distance are recovered from the
extended plane on the projected ultrafilter. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Cross.Signed

open Filter MeasureTheory StatisticalMechanics PhaseDiagram
open Function Critical Uniqueness
open scoped Classical Topology
open Selection.Threshold (Fiber)
open NonGaussian (betaChi)
open Wall.Separation
open Delete.Exterior (limits Compare Integrals measured_low)

section Exterior

variable {ι : Type*} {U : Ultrafilter ι} {N : ι → ℕ} {P : Fiber} {χ ψ : P.Charge}
  {C : ℝ → Frame P (U : Filter ι)} {R : Requirement P (U : Filter ι) N} {r M : ℝ}

theorem Realization.exterior (Y : Realization C χ ψ R) (ht : Current.BoundedTwist)
    (hd : 0 ≤ P.bottom χ) (hu : P.bottom χ ≤ 3) (he : P.bottom ψ = P.bottom χ)
    (hn : Tendsto N ↑U atTop) (hr : 32 < r) (hm : 1 ≤ M)
    (h : Integrals ↑U atTop N 2 Axial.width (sample (Axial.conjugate Y.K)) (P.bottom χ) r M 4) :
    Compare ↑U atTop N (Axial.shifted N Y.K (P.bottom χ)) (P.bottom χ) ∧
    ∃ B > (0:ℝ), Delete.Exterior.Decay ↑U atTop N
      (Axial.shifted N Y.K (P.bottom χ)) (P.bottom χ) B r := by
  rw [← he] at hd hu h ⊢
  exact measured_low ht hd hu hn Y.A.back Y.bound.le Y.adj
    (Y.retained.measured.mono fun _ hz => hz.2) hr hm h

end Exterior

namespace Sector

variable {ι : Type} {Γ : Type*} [AddCommGroup Γ] [Countable Γ]
  [MeasurableSpace Γ] [MeasurableSingletonClass Γ]
  {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
  {u : ℕ → ℕ} {Q : FieldLaw 2} {l : Filter ι} {j : ι → ℕ} {P : Fiber}
  {C : ℝ → Frame P l} {R : Label Γ → Requirement P l (u ∘ j)}
  {H : Sector P Γ} {Y : H.Family C R} {k : Label Γ}
  {U : Ultrafilter (ℕ × ι)} {V : Ultrafilter (ℝ × ℕ × ι)}
  {h : Realizes ν S p u Q}

def Planes (H : Sector P Γ) (Y : H.Family C R) (k : Label Γ)
    (h : Realizes ν S p u Q) (U : Ultrafilter (ℕ × ι)) : Prop :=
  ∀ t > (0:ℝ), ∃ᶠ m in atTop,
    ∃ c : Patch.Cut (U : Filter (ℕ × ι)) (fun z => box ⌊t * u (j z.2)⌋₊),
      Nonempty (Patch.Plane h (fun z => j z.2) t c (H.experiments Y k m) k.val)

theorem Planes.cuts (ho : H.Planes Y k h U) (hν : IsFreeBoundaryState betaChi ν)
    (hS : IsRawField S) (hj : Tendsto j l atTop)
    (hU : (U : Filter (ℕ × ι)) ≤ atTop.curry l) : H.Cuts Y k h U := by
  intro t ht
  refine (ho t ht).mono ?_
  rintro m ⟨c,⟨d⟩⟩
  have hn := hj.comp (tendsto_snd.mono_left (hU.trans curry_le_prod))
  exact ⟨c,d.labels hν hS hn⟩

theorem Planes.singular (ho : H.Planes Y k h (V.map Prod.snd)) (hν : IsFreeBoundaryState betaChi ν)
    (hS : IsRawField S) (hp : p ≠ 0) (hj : Tendsto j l atTop) (ht : Current.BoundedTwist)
    (hV : (V : Filter (ℝ × ℕ × ι)) ≤ limits l atTop)
    (hu : Compare l atTop (u ∘ j)
      (Axial.shifted (u ∘ j) (Y k).K (P.bottom (H.charge k))) (P.bottom (H.charge k)))
    {B W : ℝ} (hd : Delete.Exterior.Decay l atTop (u ∘ j)
      (Axial.shifted (u ∘ j) (Y k).K (P.bottom (H.charge k))) (P.bottom (H.charge k)) B W) :
    Exclusion.Magnetic (V : Filter _) (fun z => j z.2.2) (Y k).Q h :=
  magnetic h hν hS hp hj ht hV (ho.cuts hν hS hj (Distance.project hV)) hu hd

end Sector
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Cross.Signed
end
