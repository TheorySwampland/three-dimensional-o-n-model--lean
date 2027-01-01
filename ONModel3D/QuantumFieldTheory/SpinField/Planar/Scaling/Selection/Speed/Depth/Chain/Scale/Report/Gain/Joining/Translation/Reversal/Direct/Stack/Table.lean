module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Direct.Stack.Sample
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Direct.Stack.Complex
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Analytic

/-! Read the canonical connected pieces at the actual first height without dividing by the parameter. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Direct.Stack

open Finset Filter Metric Network Network.Flow Acceleration
open Acceleration.Support (Fiber Space)
open Acceleration.Register (Packet support subset_support)
open Acceleration.Cluster (Scheme site)
open Scaling.Selection.Letter.Period.Magnetic (N)
open Scaling.Selection.Letter.Period.Magnetic.Placement (stack)
open scoped Classical Topology

variable {κ : Type} {F : Frame κ} {u r H δ : ℝ} {a m : ℕ}
    {X : Finset Site} {T : Finset (Finset Site)}
    (g : Scheme F u r H δ m a) (η : Wide) (h : Packet H T)

set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 160000

open Acceleration.Scalar (Hull embed test test_norm test_embed)
open Shield.Frontier.Letter.Activation.Record
open Real (exp)

open Acceleration.Bundle (Activity)
open Shield.Final.Frozen (line Row)
open Scaling.Selection.Letter.Period.Magnetic.Placement (empty)

variable {v : ℝ → Tape} (p : Window v) (q : ℝ)
    (y : ℂ → Hull (Activity F u r))

def table (z : ℂ) (X : Finset Site) : ℂ :=
  if X = ∅ then 1 else output g η (split_packet g.geometry.positive.le X) q (y z) (p.field z)

theorem table_empty (z : ℂ) : table g η p q y z ∅ = 1 := ite_eq_left rfl

theorem table_regular {z : ℂ} (hz : z ∈ ball (0:ℂ) p.radius) (hy : AnalyticAt ℂ y z)
    (W : Finset Site) : Reversal.Local z W (table g η p q y) := by
  intro X _
  by_cases hX : X = ∅
  · subst X
    simp only [table_empty]
    exact analyticAt_const
  simp only [table,ite_eq_right hX]
  exact output_regular g η _ q hy (p.regular z hz)

def readings (v : Tape) (T : Finset (Finset Site)) : Row F u r → ℝ :=
  if h : Packet H T then read g η h v else 0

theorem readings_eq (v : Tape) : readings g η v T = read g η h v :=
  dite_eq_left h

theorem table_real {t : ℝ} (hv : F.diagram.level η empty * v t empty = 1)
    {x : Activity F u r} (hy : y t = embed _ x) :
    table g η p q y t (support T) = ↑(read g η h (v t) (line q x)) := by
  by_cases he : support T = ∅
  · have ht : T = ∅ := by rw [← split_support h,he,split_empty g.geometry.positive.le]
    subst T
    rw [he,table_empty,read_empty g η h hv,Complex.ofReal_one]
  rw [table,ite_eq_right he,p.real,hy,output_real]
  exact congrArg Complex.ofReal (congrFun
    ((readings_eq g η (split_packet g.geometry.positive.le (support T)) (v t)).symm.trans
      ((congrArg (readings g η (v t)) (split_support h)).trans (readings_eq g η h _))) _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Direct.Stack
end
