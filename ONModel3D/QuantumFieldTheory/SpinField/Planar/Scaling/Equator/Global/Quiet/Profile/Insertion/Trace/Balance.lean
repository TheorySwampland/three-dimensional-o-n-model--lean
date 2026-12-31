module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Insertion.Trace.Linear
import Mathlib.Tactic.Ring

/-! Exact dilation balance for the two bare spins. The shifted
endpoint contributes the constant velocity at its actual lattice
position. The remaining divergence is read away from both points. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Insertion.Frame

open NonGaussian Real MeasureTheory Stress.Fixed Set
open QFTInfra.LatticeMaximalCorrelation (shift)
open Rigid.Special.WallFilter

variable {F : Frame} {u L : ℝ} {w : Site}

def translation (F : Frame) (u : ℝ) (j : Fin 3) : Observable :=
  -Lattice.pair (F.extent u) (F.clip u) (F.defect j)

def traceVelocity (F : Frame) (u : ℝ) (w : Site) :=
  ∑ j, F.position w j * F.traceRatio (-w) (F.translation u j)

def traceBulk (F : Frame) (L u : ℝ) (w : Site) :=
  ∑ j, ∑ z ∈ box (F.extent L), F.traceWeight L u w z *
    (F.position z j * F.traceRatio w (shift z (F.defect j)))

def tracePart (F : Frame) (L : ℝ) (w : Site) (j : Fin 3) :=
  ∑ z ∈ box (F.extent L), F.clip L z * (F.position z j * F.traceRatio w (shift z (F.defect j)))

private theorem ratio_neg (F : Frame) (w : Site) (X : Observable) :
    F.traceRatio w (-X) = -F.traceRatio w X := by
  rw [← neg_one_smul ℝ X,traceRatio_smul,neg_one_mul]

private theorem pair_bounded {X : Observable} (hx : IsBoundedObservable X)
    (n : ℕ) (f : Site → ℝ) : IsBoundedObservable (Lattice.pair n f X) :=
  IsBoundedObservable.finsetSum _ (fun z => (hx.translate z).smul (f z)) _

theorem traceRatio_flux (ha : IsBoundedObservable F.A)
    (hy : ∀ j, IsBoundedObservable (F.defect j)) (u : ℝ) (w : Site) :
    F.traceRatio w (F.flux u) =
      -F.traceRatio w (Lattice.pair (F.extent u) (F.clip u) F.A) - ∑ j, F.tracePart u w j := by
  let P := fun j => Lattice.pair (F.extent u) (fun z => F.clip u z * F.position z j) (F.defect j)
  have hp (j : Fin 3) : IsBoundedObservable (P j) := pair_bounded (hy j) _ _
  have hn : IsBoundedObservable (-Lattice.pair (F.extent u) (F.clip u) F.A) := by
    rw [← neg_one_smul ℝ]
    exact (pair_bounded ha _ _).smul _
  change F.traceRatio w (-Lattice.pair (F.extent u) (F.clip u) F.A - ∑ j, P j) = _
  rw [traceRatio_difference F w hn (IsBoundedObservable.finsetSum _ hp _),ratio_neg,
    traceRatio_sum F w _ hp]
  simp only [P,tracePart,traceRatio_pair F w _ _ (hy _),mul_assoc]

theorem traceBulk_eq (hν : IsFreeBoundaryState betaChi F.ν)
    (hu : 0 < u) (hR : 1 ≤ u*exp F.t) (hL : ‖F.position w‖ + 4*u ≤ L)
    (hy : ∀ j, IsBoundedObservable (F.defect j)) :
    F.traceBulk L u w =
      (∑ j, F.tracePart L w j) - (∑ j, F.tracePart u w j) -
        (∑ j, F.tracePart u (-w) j) + F.traceVelocity u w := by
  rw [traceBulk,traceVelocity,← Finset.sum_sub_distrib,← Finset.sum_sub_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [traceWeight_sum hu hR hL,translation,ratio_neg,traceRatio_pair F _ _ _ (hy j),mul_neg,
    Finset.mul_sum]
  simp only [tracePart,position_add,Pi.add_apply,traceRatio_shift hν (hy j),add_mul,
    mul_add,Finset.sum_add_distrib]
  rw [show (∑ z ∈ box (F.extent u), F.clip u z *
      (F.position w j * F.traceRatio (-w) (shift z (F.defect j)))) =
      ∑ z ∈ box (F.extent u), F.position w j * (F.clip u z *
        F.traceRatio (-w) (shift z (F.defect j))) from
    Finset.sum_congr rfl fun _ _ => mul_left_comm ..]
  ring

theorem traceBalance (hν : IsFreeBoundaryState betaChi F.ν)
    (hu : 0 < u) (hR : 1 ≤ u*exp F.t) (hL : ‖F.position w‖ + 4*u ≤ L)
    (ha : IsBoundedObservable F.A) (hy : ∀ j, IsBoundedObservable (F.defect j)) :
    F.traceSum L u w =
      F.traceRatio w (F.flux u) + F.traceRatio (-w) (F.flux u) +
        F.traceVelocity u w - F.traceRatio w (F.flux L) - F.traceBulk L u w := by
  rw [traceSum_eq hν hu hR hL ha,traceBulk_eq hν hu hR hL hy,
    traceRatio_flux ha hy,traceRatio_flux ha hy,traceRatio_flux ha hy]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Insertion.Frame
end
