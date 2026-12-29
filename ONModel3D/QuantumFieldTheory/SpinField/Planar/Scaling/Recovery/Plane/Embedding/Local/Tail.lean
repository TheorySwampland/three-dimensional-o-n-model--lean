module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Embedding.Local.Support
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Embedding.Local.Support.Face
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Remote
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Opening.Guard.Frame

/-! The full-plane prediction of a bounded compact test can be
approximated by a fixed physical window of original angles. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Embedding.Local

open Critical Scaling Filter MeasureTheory Set StatisticalMechanics
open NonGaussian (betaChi)
open Strong.Exterior (Cylinder)
open Strong.Mesh (field)
open Equator.Loop.Time
open Equator.Contact.Outer.Entry.Reveal (seen)
open Stress.Fixed.Gap.Report (Test)
open UniqueCFT.Entropy
open scoped Topology

theorem prediction_tail {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {a : ℕ → Spacing} {t : ℕ → ℝ} {V : Ultrafilter Light.Index}
    {Y : Field 2 → ℝ} (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (ht : Tendsto t atTop atTop) (ha : ∀ n, (a n).val = (Real.exp (t n))⁻¹)
    (hy : Cylinder univ Y) (hb : ∀ ω, |Y ω| ≤ 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ A : ℕ → Finset Sweep.Site, Light.Plane.Framed V t (fun n _ => A n) ∧
      ∀ᶠ n in atTop,
        (∫ σ, ((ν.toMeasure[Y ∘ field S z (a n) | seen (A n)]) σ -
          (ν.toMeasure[Y ∘ field S z (a n) | face]) σ)^2 ∂ν.toMeasure) ≤ ε := by
  obtain ⟨N,hN,hP⟩ := lattice_support hy hS z ht ha
  obtain ⟨M,_,hM⟩ := Remote.eventually_prediction hν hN hε
  let A n := Equator.Plane.layer (M*meshRadius t n)
  refine ⟨A,framed_layer V t M,?_⟩
  filter_upwards [hP,(meshRadius_tendsto ht).eventually hM] with n hp hn
  let J := Equator.Prior.flat (A n)
  let P := box (N*meshRadius t n)
  let Q := Stiffness.Markov.level 0 0 \ (box (M*meshRadius t n) : Set Site)
  have hmove (m : ℕ) : move 0 (box m) = box m := by
    ext x
    simp
  have hsub : P ⊆ move 0 (box (N*meshRadius t n)) := by rw [hmove]
  have hsep : Disjoint Q (move 0 (box (M*meshRadius t n)) : Set Site) := by
    rw [hmove]
    exact Set.disjoint_left.mpr fun _ hx hy => hx.2 hy
  have htest : Test (Y ∘ field S z (a n)) 1 :=
    ⟨hy.continuous.measurable.comp (lattice_scaled hS z (a n)).1,fun σ => hb _⟩
  have hbound := hn 0 J P Q (Equator.Arm.Opening.Guard.flat_flat (A n)) hsub hsep _ htest hp
  have hJ : Cell.information (J : Set Site) = seen (A n) := (seen_layer _).symm
  have hface : Cell.information ((J : Set Site) ∪ Q) = face := by
    change Cell.information ((Equator.Prior.flat (Equator.Plane.layer (M*meshRadius t n)) : Set Site) ∪
      (Stiffness.Markov.level 0 0 \ (box (M*meshRadius t n) : Set Site))) = face
    rw [face_split,Cell.information_eq]
  rw [hJ,hface] at hbound
  refine le_trans ?_ hbound
  exact le_of_eq (integral_congr_ae (.of_forall fun _ => sub_sq_comm _ _))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Embedding.Local
end
