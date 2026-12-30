module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Chain.Marked.Table
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Source.Local.Chain.Motion.Central
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Work.Rotation.Control

/-! Weighted rigid derivative bounds with arbitrary thermal marks. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Mesh.Chain.Marked

open Stress Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Mesh Stress.Fixed.Construction.Mesh.Chain
open QFTInfra.Foundation Matrix MeasureTheory
open Critical NonGaussian Scaling Filter
open Response (mesh mesh_val)
open scoped ContDiff Topology
open Stress.Fixed.Construction.Mesh.Chain.Variation
open Stress.Fixed.Construction.Mesh.Chain.Marked (Fits Mild Reads restrict)
open Posterior
open Root (Trim)
open _root_.QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Source.Local.Report
  (weighted_row Weighted motionPrice)
open Response.Probe (Bounds MotionAt)

variable {β : ℝ}
variable {I J : Type} {S : Layout I} {P : Plan} {T : Grid.Table I} {U : Grid.Table J}
    {e : J ↪ I} {D R N : ℝ} {L : ℕ}

theorem Prepared.restrict {j : ℕ} (h : Prepared β S P R N L j) (e : J ↪ I) :
    Prepared β (restrict S e) P R N L j :=
  ⟨h.base, fun u => h.room (e u.1,u.2), fun u => h.fits (e u.1,u.2)⟩

theorem Reads.mild (h : Reads S P T) (hs : Prepared β S P R N L 0) :
    (∀ u, Mild P.law L (T.signal u)) ∧
    (∀ i a c, Mild P.law L ⇑(h.data.drive i (Chain.probe a) c)) ∧
    (∀ i a b c, Mild P.law L ⇑(h.acceleration.change i a b c)) := by
  refine ⟨fun u => ?_, fun i a c => ?_, fun i a b c => ?_⟩
  · rw [← h.signal]
    exact (hs.room u).signal_mild (hs.fits u) (by decide)
  · change Mild P.law L (Flow.full h.data a (i,c))
    rw [← h.first]
    exact (hs.room (i,c)).first_mild (hs.fits (i,c)) (by decide) a
  exact (hs.room (i,c)).second_mild (hs.fits (i,c)) (by decide) a b

variable [Fintype I] [Fintype J]

theorem Reads.central (h : Reads S P T) (hs : Prepared β S P R N L 0)
    (hm : (Fintype.card (I × Fin 2) : ℝ) ≤ L) :
    Central h.acceleration P.law L :=
  h.realizes.central (hs.admissible rfl hm)

variable {h a B : ℝ} {n : ℕ}

theorem weighted_of_prepared (hs : Reads S P T) (hp : Prepared β S P R N L 0)
    (ht : Bounds P.law h a B T) {i : I} (hu : Trim {T with root := i} U e D)
    (ha : 0 < a) (hB : 1 ≤ B) (hr : 32 ≤ a * L) (hb : B ≤ L)
    (hm : (Fintype.card (J × Fin 2) : ℝ) ≤ L) (hv : MotionAt L)
    (f : Fin n ↪ I × Fin 2) (c : ℝ) :
    Weighted P.law T U e f c (motionPrice a B c n L) := by
  have hs' := (hs.reroot i).trim hu
  have hp' := hp.restrict e
  obtain ⟨h₁, h₂, h₃⟩ := Reads.mild hs' hp'
  have hn := Reads.central hs' hp' hm
  have hx := Real.exp_pos (-13 * (L : ℝ))
  have hy : 1 ≤ Real.exp (13 * (L : ℝ)) := Real.one_le_exp_iff.mpr (by positivity)
  have hw := weighted_row (ht.reroot i) hu ha hB hp.base.schedule.size hr hb hm f c
  let Z := hs'.acceleration
  refine ⟨fun p => Z.ordered P.law (output U.signal (Trim.restrict e p)), ?_, ?_⟩
  · intro j b d
    exact hw (fun y => (Z.ordered P.law y).totalPair j b d)
      ((Z.totalPair_square hx hy h₁ h₂ h₃ j b d).mono (hv.card hm))
      (fun y ht' => (hn y ht').1 j b d)
  intro j k hjk b d g
  exact hw (fun y => (Z.ordered P.law y).totalTriple j k b d g)
    ((Z.totalTriple_square hx hy h₁ h₂ h₃ j k b d g).mono (hv.card hm))
    (fun y ht' => (hn y ht').2 j k hjk b d g)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Mesh.Chain.Marked
end
