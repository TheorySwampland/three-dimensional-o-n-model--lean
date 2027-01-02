module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Integral.Seam.Transfer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Integral.Seam.Covariance
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Room.Distant
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density.Exterior

/-! The distant volume and the vacuum subtraction use the same shell transformation at every depth. Their final weight can differ. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Integral.Seam

open Finset Network Network.Flow
open Mark.Tree (nodes nodes_join)
open Mark.Orbit (polarity)
open Calibration.Symmetry
open Recovery.Letter.Restart.Symmetry (Group3)
open Scaling.Selection.Letter.Period.Magnetic.Recovery.Full (polarity_join)
open QFTInfra.Foundation (Point)
open scoped Classical

variable {κ : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {F : Frame κ} {T : Tuning κ} {o : F.Tables} {d : ℕ}
    {M : Motor F T d o} {W : Flow.Family → ℝ}
    {w v : Flow.Family} {q : Flow.Sphere}
    {i j : Fin F.ends.count}

set_option maxHeartbeats 1100000
set_option maxRecDepth 4096

open MeasureTheory
open Joint.Density (staged funded Priced)

omit [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ] in
theorem beyond (F : Frame κ) (T : Tuning κ) (R : Rigid) (w v : Flow.Family)
    (q : Flow.Sphere) (n : ℕ) (y : Point 2) :
    (((w,q),n),y) ∈ F.beyond T (Prod.snd : Hulled → Flow.Sphere) 0 ↔
    (((v,R.sphere q),n),R.point y) ∈ F.beyond T (Prod.snd : Hulled → Flow.Sphere) 0 := by
  simp only [Frame.beyond,Set.mem_ofPred_eq,Rigid.sphere,R.gap]

theorem Covariance.exterior (H : Covariance M W) (R : Rigid)
    (hw : Room.Enclosure F w q) (hv : Room.Enclosure F v (R.sphere q))
    (σ : Hulled × ℕ → Flow.Family) (hσ : Measurable σ) (C : Weight Hulled)
    (c : ℝ) (k : Fin d)
    (hprice : ∀ (a : Hulled) (n : ℕ), let u := pad (σ (a,n)) a.2
      |F.puff n| * F.diagram.amp u * Real.exp (max 0 (F.diagram.size u - C.size a)) ≤
        F.bound * C.amp a)
    (hr : ∀ {w : Flow.Family} {q : Flow.Sphere}, Room.Enclosure F w q → ∀ n,
      let u := σ ((w,q),n)
      Room.Region F T F.bound u (pad u q)
        {y | (((w,q),n),y) ∈ F.beyond T (Prod.snd : Hulled → Flow.Sphere) 0} 1)
    (hn : ∀ n, (nodes (σ ((w,q),n))).image R.item = nodes (σ ((v,R.sphere q),n)))
    (hs : ∀ n, polarity R.turn.2 (σ ((w,q),n)) = c)
    (ha : ∀ n y, (((w,q),n),y) ∈ F.beyond T (Prod.snd : Hulled → Flow.Sphere) 0 →
      Room.Avoids F T (σ ((w,q),n)) y) :
    let D := F.exterior T M.density M.density_weight (F.flat o) rfl σ hσ
      Prod.snd measurable_snd 0 C
    D.form W ((w,q),k) = c * D.form W ((v,R.sphere q),k) := by
  intro D
  let Z := F.beyond T (Prod.snd : Hulled → Flow.Sphere) 0
  have hZ : MeasurableSet Z := F.measurableSet_beyond T measurable_snd 0
  let τ : Hulled × ℕ → Flow.Family := fun p => pad (σ p) p.1.2
  have hτ : Measurable τ := measurable_pad.comp (hσ.prodMk (measurable_snd.comp measurable_fst))
  let X := staged M.density M.density_weight σ hσ Z hZ (F.diagram.pull τ hτ) T.fine
  let Y := C.pull (Prod.fst : Hulled × Fin d → Hulled) measurable_fst
  have hp (a : Hulled) : Tally.Paid X Y (a,k) := by
    have hh : Priced F (F.diagram.pull τ hτ) Y a := fun _ n => hprice a n
    exact fun n => Weight.trim_eq (funded M.density M.density_weight σ hσ Z hZ
      _ _ a T.fine hh k n)
  refine Tally.count (F.flat o) rfl (hp (w,q)) (hp (v,R.sphere q)) c ?_
  intro n
  rw [← hs n]
  exact transfer M.density M.density_weight σ hσ Z hZ τ hτ σ hσ Z hZ τ hτ
    (a := ((w,q),n)) (b := ((v,R.sphere q),n)) k R (hn n) (hr hw n) (hr hv n)
    (beyond F T R w v q n) (ha n) (fun h h' => pad_empty F h h' _ _) H.density

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Integral.Seam
end
