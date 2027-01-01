module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Seam.Kernel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Transfer.Transport

/-! The price change of the marked row is independent of the width used for its Taylor sum. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start

open Network Network.Flow
open scoped Classical

variable {V G H : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup H] [NormedSpace ℝ H]
    {k l m n : ℕ}

namespace Seam

open Filter MeasureTheory Set
open Letter.Period.Magnetic (N normal)
open scoped Topology NNReal


open Network.Flow.Room
open Support (Carrier Fiber)
open QFTInfra.Foundation (Point radius)
open Stress.Fixed.Construction.Mesh.Root (embed)

variable {κ : Type} {F : Frame κ} {T : Tuning κ} {q : Flow.Sphere}
    {r u K c : ℝ} {w v : Flow.Family} {X : Finset Site} {a : Wide}

open Transfer (Pair)
open Transfer.Shell (Root)

variable {p : Root} {Y : Finset Site} {x : Site} {s : Flow.Sphere}
    {b : Pair F} {a₀ : Wide}

open Transfer.Shell (test)
open Precision.Seed (Bare)

variable {B : ℝ → Operator} {ρ : ℝ≥0} {t : ℝ} {θ : Wide}
    (e : Expansion B K ρ t) (hs : 0 < ρ) (h : ∀ x, Law F u r a₀ (B x))
    (hw : a₀.val < θ.val) (hK : 1 ≤ K)

theorem natural (X : Finset Site) : (bare e hs h hw hK X).Natural := by
  refine Transfer.natural _ ?_
  intro a b ha hb n w f g he
  rw [kernel_eval e hs h hw hK ha,kernel_eval e hs h hw hK hb,Finset.mul_sum,Finset.mul_sum]
  exact Finset.sum_congr rfl fun m hm =>
    (law_coeff e hs h n).agree w.property (mem_markSet.mp hm) ha hb _ _
      (Transfer.Shell.test_balance he (mark m w))

theorem located (X : Finset Site) : (bare e hs h hw hK X).Located :=
  Bare.located_ofRows hw hK (rows e hs h X)

end Seam

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start
end
