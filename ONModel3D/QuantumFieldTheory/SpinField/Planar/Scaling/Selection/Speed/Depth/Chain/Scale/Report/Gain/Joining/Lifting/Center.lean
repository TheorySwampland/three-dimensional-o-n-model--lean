module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Lifting.Enlarge
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Lifting.Match

/-! At the physical center use the all-order local packet estimate
and bounded inverse powers. None of these all-order hypotheses is
required on a common open neighborhood. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Lifting.Lattice

open Filter Finset MeasureTheory Reference Carrier
open Critical NonGaussian
open Meet.Reading (Hilbert)
open Selection.Letter.Packet.Field (Model)
open Selection.Letter.Packet.Field.Low (Observation Outer)
open Selection.Letter.Packet.Field.Annulus.Symmetry (fixedEigen)
open Uniqueness.Rank.Radial.Wall.Read (space)
open Stress.Insertion.Radial (Lowest)
open LocalTest (regular)
open Carrier.Spin.Signal (SeriesBounds Observes symmetricSubspace advance_symmetric series_symmetric)
open scoped Classical Topology

variable {A F : Type} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {Q : FieldLaw 2} {Δ d : ℝ} {m : ℕ}
    {v : Model Q Δ m A} {w : space Q Δ}

open Spectrum (Admitted)
open Carrier.Balance (FixedOn NormLE)
open Carrier.Contact (model_positive)

variable {V : Hilbert v.q} {n a k t r : ℕ} {C D : ℝ}

open Tier (lo)
open Selection.Letter.Packet.Field.Plane (partialSum partial_eq)

variable {f : Frame (base v) F} {N : ℕ} {A₀ B c R : ℝ}
    {u : f.Coordinates a N C} {z : F}

open Carrier.Balance
open Joining.Lifting.Frame (enlarge enlarged_kernel)

theorem Match.permanent (h : Match u) (he : Outer v) (hu : u.Updates)
    (hR : 0 < R) (hf : ∀ z, ‖f.shift z‖ ≤ R*‖z‖)
    (hi : ∀ n : ℕ, ∀ z, ‖(f.shift⁻¹^n) z‖ ≤ R*‖z‖)
    (hg : ∀ k ≥ (2:ℕ), ∃ c > (0:ℝ), ∃ B > (0:ℝ), ∃ e ≥ (0:ℝ), f.Crude (4*k) c B e) :
    f.Permanent := by
  obtain ⟨j,d,hd,hj⟩ := geometric v he
  obtain ⟨C₂,_,h₂⟩ := hj 2 le_rfl
  apply Frame.permanent
  intro k hk
  obtain ⟨c,hc,B,hB,e,he',hb⟩ := hg k hk
  obtain ⟨D,_,hk'⟩ := hj k hk
  let P := max R (max C (max B (max C₂ D)))
  have hr : R ≤ P := le_max_left _ _
  have hP := hR.trans_le hr
  have h₀ : C ≤ P := le_max_of_le_right (le_max_left _ _)
  have h₁ : B ≤ P := le_max_of_le_right (le_max_of_le_right (le_max_left _ _))
  have h₃ : C₂ ≤ P := le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_left _ _)))
  have h₄ : D ≤ P := le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_right _ _)))
  let w := enlarge u (le_max_left a j) h₀ hP.le
  refine ⟨max a j,N,c,hc,P,hP,d,hd,e,he',⟨w,hu,?_,?_,Frame.increase h₁ hb,?_,?_⟩⟩
  · exact Frame.bound_inverse hP.le (half_pos hd) (fun n z =>
      (hi n z).trans (mul_le_mul_of_nonneg_right hr (norm_nonneg _)))
  · exact fun z => (hf z).trans (mul_le_mul_of_nonneg_right hr (norm_nonneg _))
  · exact enlarged_kernel (w := u) (le_max_left _ _) h₀ hP.le (le_max_right _ _) h₃
      (fun r V hv ht hz => h₂ r V hv ht (h.zero hv ht hz))
  · exact enlarged_kernel (w := u) (le_max_left _ _) h₀ hP.le (le_max_right _ _) h₄
      (fun r V hv ht hz => hk' r V hv ht (h.zero hv ht hz))

theorem Match.detected (h : Match u) (he : Outer v) (hu : u.Updates)
    (hR : 0 < R) (hf : ∀ z, ‖f.shift z‖ ≤ R*‖z‖)
    (hi : ∀ n : ℕ, ∀ z, ‖(f.shift⁻¹^n) z‖ ≤ R*‖z‖)
    (hg : ∀ k ≥ (2:ℕ), ∃ c > (0:ℝ), ∃ B > (0:ℝ), ∃ e ≥ (0:ℝ), f.Crude (4*k) c B e)
    {ν : Collision.State} {S : LatticeFamily} {p : RealTest}
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (hQ : Q ∈ clusterLaws ν S p) : f.Detected :=
  Lattice.detected hν hS hp hQ he (h.permanent he hu hR hf hi hg) (supported_seed u)
    (h.eigen hu hν hS hp hQ)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Lifting.Lattice
end
