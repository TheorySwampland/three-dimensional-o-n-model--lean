module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Transport.Volume
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Transport.Even
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Transport.Normalize
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Asymmetric.Target
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A small nonradial weight supplies the power missing from the even estimate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment

open Real Set Stress.Fixed NonGaussian Critical
open Equator.Quiet.Profile
open Equator.Quiet.Profile.Insertion
open Equator.Quiet.Profile.Insertion.Frame
open Equator.Quiet.Profile.Price (Paid Hole)
open QFTInfra.Foundation (Point)
open QFTInfra.LatticeMaximalCorrelation (shift shift_zero)
open Rigid.Special.Source.Distant (Dose trial)
open Rigid.Special.Source.Insertion (mean_sub mass_pos)
open Frame.Shell (δ)

namespace Transport

variable {F : Frame} {g : Primitive.Control} {B d r u v w b M C a q l σ K H G x : ℝ}
    {z : Site} {f k ω : Point 2 → ℝ} {P : Pricing F.ν B} {T : Rate F.ν}
    {S : Shell F.ν B g} {p : Hole} {U R L A Q s : ℝ} {X : Observable}


open MeasureTheory Stress.Fixed.Construction.Mesh
open Rigid.Special.WallFilter (Scalar Polar)
variable {Z : Site → ℝ} {s₀ : ℝ} {i : Fin 3}

namespace Wall

variable (h : Wall F S r R)
include h


theorem minor (hz : ‖F.position z‖ ∈ Icc r (2*r))
    (ha : Local F S.P f l R d L) (hl : l ≤ S.W*r) (hH : 0 ≤ H) (ht : Last F f R H) :
    r / R * |F.mean f (F.mask (S.W*r) 0 f (F.interaction z)) - Asymmetric.vacuum F z| ≤
      bill S L d R H * terminal F S r R := by
  have hb : IsBoundedObservable (F.interaction z) :=
    (h.scalar.bounded.translate z).mul h.scalar.bounded
  have he := Frame.mask_mean_centered ha.ready.smooth ha.source hb (S.W*r) 0
  have he' : Asymmetric.vacuum F z = ∫ η, F.interaction z η ∂F.ν.toMeasure := by
    rw [Asymmetric.vacuum,Frame.interaction,mul_comm F.A]
  rw [he',he]
  have hs : 1+3*S.η ∈ Ico (0:ℝ) (9/4) := by
    constructor <;> linarith only [S.small.1,S.small.2]
  obtain ⟨hm,hp⟩ := h.centered hz
  have hc := hp.mean ha hl h.order hs hH ht
  have hr := h.positive
  have hR := h.last_pos
  have hd := ha.size.1
  have hv := S.E.price
  have hu := spend_nonneg (P := S.P) ha.cost hd.le hR.le hH hs.2
  let A := (prediction F.A (Count.inner (exp F.t) r))^2
  have hA : 0 ≤ A := sq_nonneg _
  have hc' := mul_le_mul_of_nonneg_left h.reduce
    (show 0 ≤ S.E.C * spend S.P L (1+3*S.η) d R H * A by positivity)

  have hx : r/R ≤ 1 := (div_le_one hR).mpr (h.grow.trans h.order)
  unfold bill
  rw [add_mul]
  refine (mul_le_mul_of_nonneg_left (abs_add_le _ _) (by positivity : 0 ≤ r/R)).trans ?_
  rw [mul_add]
  refine add_le_add ?_ ?_
  · refine (mul_le_mul_of_nonneg_left hc (by positivity : 0 ≤ r/R)).trans ?_
    refine le_trans (le_of_eq ?_) (hc'.trans_eq ?_) <;> simp only [terminal,A] <;> ring
  refine (mul_le_of_le_one_left (abs_nonneg _) hx).trans ?_
  rw [abs_mul]
  have hn := (ha.deviation hl h.order).trans (h.normalize hd.le ha.cost)
  refine (mul_le_mul hm hn (abs_nonneg _) ((abs_nonneg _).trans hm)).trans_eq ?_
  unfold terminal
  ring

end Wall
end Transport

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment
