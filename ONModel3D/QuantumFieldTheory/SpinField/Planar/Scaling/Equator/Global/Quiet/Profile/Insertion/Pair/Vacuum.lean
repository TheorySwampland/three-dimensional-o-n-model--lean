module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Insertion.Pair.Compare
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Insertion.Pair.Even
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Insertion.Pair.Radius
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Insertion.Pair.Normalize
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! At a common hole the discrepancy from the vacuum correlation
splits into a normalization error of order nine quarters and the
strict even gain on the centered product. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Insertion.Frame

open Real Set Stress.Fixed
open QFTInfra.Foundation (Point)
open QFTInfra.LatticeMaximalCorrelation (shift shift_zero)
open Price (Paid)
open Rigid.Special.Source.Insertion (mean_sub mean_smul mass_pos)

open Critical NonGaussian MeasureTheory

variable {F : Frame} {z : Site} {B r w d J u v : ℝ} {P : Pricing F.ν B}
    {f ω : Point 2 → ℝ}

theorem Ready.vacuum (h : F.Ready P w) (hν : IsFreeBoundaryState betaChi F.ν)
    (hf : PositiveSource f B) (e : EvenWall F.ν) (hr : 128 ≤ r*exp F.t)
    (hn : e.N ≤ Count.inner (exp F.t) r) (hz : ‖F.position z‖ ∈ Icc r (2*r))
    (hw : 8192*(e.k:ℝ)*r ≤ w) (hwd : w ≤ d) (hd : 8*d ≤ 1)
    (hx : IsScalarProbe F.A)
    (hs : DependsOn F.A (box (Count.inner (exp F.t) r) : Set Site))
    (hj : |F.pair u v z f ω - F.mean f (F.mask w 0 f (F.interaction z))| ≤ J) :
    let A := (prediction F.A (Count.inner (exp F.t) r))^2
    |F.pair u v z f ω - ∫ σ, F.interaction z σ ∂F.ν.toMeasure| ≤
      J + (e.D*A*(expense (8*w)*P.C) +
        (P.A + transferCost P.A P.C e.p)*(e.C * (8192*r/d)^e.p * A)) := by
  intro A
  obtain ⟨hm,hb,hl,hg⟩ := e.estimate hn (annulus_of_radius hr hz) hx hs
  have he := h.normalization hν hf
    (show IsBoundedObservable (F.interaction z) from (hx.bounded.translate z).mul hx.bounded) 0
  have hC : 0 ≤ expense (8*w)*P.C :=
    mul_nonneg (expense_mem ⟨by linarith only [h.positive],h.small⟩).1.le P.field.positive.le
  have hp : e.p ∈ Ico (0:ℝ) (9/4) :=
    ⟨by linarith only [e.power.1],by linarith only [e.power.2]⟩
  have ht := h.wall_transfer hν hf hr e.large hw hwd hd hp e.price.le (sq_nonneg _)
    hb hl (fun t _ => hg (Count.inner (exp F.t) t))
  refine (abs_sub_le _ _ _).trans (add_le_add hj ?_)
  have h₁ := he.trans (mul_le_mul_of_nonneg_right hm hC)
  exact (sub_le_iff_le_add.mp ((abs_sub_abs_le_abs_sub _ _).trans h₁)).trans
    (add_le_add le_rfl ht)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Insertion.Frame
