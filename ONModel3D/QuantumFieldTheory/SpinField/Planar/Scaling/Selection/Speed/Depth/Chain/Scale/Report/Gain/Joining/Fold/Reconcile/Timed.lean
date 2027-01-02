module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Reconcile.Base
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Reconcile.Clock
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Formula

/-! Read the two ends at their own periods before taking any matrix inverse. The time argument is an integer displacement from the top visit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile

open Network
open Network.Flow (Frame Wide Tuning)
open Network.Flow.Joint.Density (bridgeMatrix)

variable {κ : Type} {F : Frame κ}

/-- The common physical scale is the lower endpoint of the arm.
The table normalizes each word separately, even inside the Gram matrix. -/
def byPeriod (o : F.Tables) (u : Wide) (l : ℕ) (θ : ℤ → Table.Map F.Tone)
    (w : Flow.Family) : ℝ :=
  Flow.value F.cost F.period_pos
    (F.put o u.width (θ (Flow.period F.ratio.val F.period w - (((l+1)*F.long : ℕ) : ℤ))))
    u.width w

theorem bridge_read (o : F.Tables) (u : Wide) (l : ℕ) (θ : ℤ → Table.Map F.Tone)
    (i j : Fin F.ends.count) :
    byPeriod o u l θ (F.bridge i j (l+1)) = Flow.value F.cost F.period_pos
      (F.put o u.width (θ (-bridgeLag F i j l))) u.width (F.bridge i j (l+1)) := by
  rw [bridgeLag,neg_sub]
  rfl

theorem gram_read (o : F.Tables) (u : Wide) (l : ℕ) (θ : ℤ → Table.Map F.Tone)
    (i j : Fin F.ends.count) :
    byPeriod o u l θ (F.bridge i j 0) = Flow.value F.cost F.period_pos
      (F.put o u.width (θ (-gramLag F i j l))) u.width (F.bridge i j 0) := by
  rw [gramLag,neg_sub]
  rfl

variable {ι : Type} [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {r : ℕ} {N : Tuning κ} {o : F.Tables} {V : Flow.Family → ℝ}
    (B : F.Solvable ι N r o V) (u : Wide)

/-- The unprojected arm including the inverse at the lower endpoint. -/
def timed (l : ℕ) (a c : κ) (θ : ℤ → Table.Map F.Tone) :=
  openArm B (byPeriod o u l θ) l a c

theorem timed_const (l : ℕ) (a c : κ) (x : Table.Map F.Tone) :
    timed B u l a c (fun _ => x) = atBase B u l a c x := rfl

theorem gram_form (hp : F.Paid N F.bound) (l : ℕ) (θ : ℤ → Table.Map F.Tone) (a c : κ) :
    B.twin.form (byPeriod o u l θ) (a,c) =
      Flow.entry a c (Ring.inverse (Flow.matrix (Flow.bounded (fun p : κ × κ =>
        bridgeMatrix F (byPeriod o u l θ) 0 p.1 p.2)))) := by
  have h : (F.pairing o).form (byPeriod o u l θ) = fun p : κ × κ =>
      bridgeMatrix F (byPeriod o u l θ) 0 p.1 p.2 := by
    funext p
    exact Flow.Frame.pairing_form hp o _ p.1 p.2
  rw [Flow.Frame.Solvable.twin,Flow.Frame.dual,Flow.Symbol.inverse_form,h]

theorem bridge_form (l : ℕ) (θ : ℤ → Table.Map F.Tone) (a c : κ) :
    timed B u l a c θ = (F.ratio.val^3)^(l+1) *
      ∑ i, (∑ b : Fin F.ends.count × Fin F.ends.count,
        (F.ends.left a b.1 * F.ends.right i b.2) * Flow.value F.cost F.period_pos
          (F.put o u.width (θ (-bridgeLag F b.1 b.2 l))) u.width (F.bridge b.1 b.2 (l+1))) *
        B.twin.form (byPeriod o u l θ) (i,c) := by
  simp only [timed,openArm,bridgeMatrix,Matrix.of_apply,smul_eq_mul,bridge_read]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile
end
