module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Bundle.Homogeneous
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Bundle.Expansion

/-! A coefficientwise symmetry is preserved by the
series value even for an argument outside its disk. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Bundle

open Filter
open scoped Topology


open scoped Classical ENNReal
open Network Network.Flow
open Network.Flow.Slot (Mass Local)
open Letter.Period.Magnetic (N)
open Stress.Fixed.Construction.Mesh.Root (embed)
open Support (Space Fiber Carrier)
variable {κ : Type} {F : Frame κ} {u v r A : ℝ} {η θ : Wide} {X : Finset Site}

open scoped Classical
open ContinuousLinearMap (fst snd)
variable {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] {n : ℕ}
open Support (displace slide shift_one)
open Register (shift_card)
variable {z : Site} {Y : Finset Site}

theorem Expansion.homogeneous_run (e : Expansion F u r A G) (t : ℝ) (v : G)
    (he : ∀ n (z : Site) (X Y : Finset Site) (h : Register.shift z X = Y), X.Nonempty →
      e.terms Y n (fun _ => (t,v)) = displace h (e.terms X n (fun _ => (t,v)))) :
    e.series.run t v ∈ homogeneous F u r A := by
  rw [Multi.Series.run,FormalMultilinearSeries.sum]
  refine tsum_mem homogeneous_closed fun n z X Y h => ?_
  rcases Finset.eq_empty_or_nonempty X with rfl | hx
  · have hy : Y = ∅ := Finset.card_eq_zero.mp (by rw [← h,shift_card,Finset.card_empty])
    subst hy
    simp [view]
  have hy : Y.Nonempty := h ▸ Register.shift_nonempty z hx
  rw [e.reading hy,e.reading hx,he n z X Y h hx]


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Bundle
end
