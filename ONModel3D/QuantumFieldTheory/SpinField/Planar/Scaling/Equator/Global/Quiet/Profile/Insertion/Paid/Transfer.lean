module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Insertion.Paid.Step
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Price.Dyadic
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Insertion.Transfer
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The signed transfer cost holds in the entire family of free
volumes containing the final source hole. This form allows later
pairing with another priced local insertion. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Insertion.Frame

open Real Set Stress.Fixed
open QFTInfra.Foundation (Point)
open QFTInfra.LatticeMaximalCorrelation (shift)
open Price (Paid)

variable {F : Frame} {B u v r d p Q : ℝ} {P : Pricing F.ν B} {f : Point 2 → ℝ} {X : Observable}

theorem Ready.paid_step (h : F.Ready P r) (hu : r ≤ u) (huv : u ≤ v) (hv : 8*v ≤ 1)
    (hf : PositiveSource f B) (hx : IsBoundedObservable X)
    (hs : DependsOn X (box (Count.inner (exp F.t) r) : Set Site)) (z : Site) :
    Paid (F.region z v) (F.site f) (F.mask u z f (shift z X) - F.mask v z f (shift z X))
      (P.A * prediction X (Count.inner (exp F.t) u) * (expense (8*v)*P.C)) := by
  have hl := h.segment le_rfl (hu.trans huv) hv
  obtain ⟨_,hq⟩ := hl.fits hu z hx hs
  exact hq.paid_step (h.positive.trans_le hu) huv (h.extend (hu.trans huv) hv) hf

theorem Ready.paid_terminal (h : F.Ready P r) (hr : r ≤ d) (hd : 8*d ≤ 1)
    (hf : PositiveSource f B) (hx : IsBoundedObservable X)
    (hs : DependsOn X (box (Count.inner (exp F.t) r) : Set Site)) (z : Site) :
    Paid (F.region z d) (F.site f) (F.mask d z f (shift z X))
      (P.A * prediction X (Count.inner (exp F.t) d)) := by
  have hl := h.segment le_rfl hr hd
  obtain ⟨_,hq⟩ := hl.fits hr z hx hs
  exact hq.paid_terminal (h.extend hr hd) hf

theorem Ready.paid_change (h : F.Ready P r) (hr : r ≤ d) (hd : 8*d ≤ 1)
    (hf : PositiveSource f B) (hx : IsBoundedObservable X)
    (hs : DependsOn X (box (Count.inner (exp F.t) r) : Set Site)) (z : Site)
    (hp : p ∈ Ico (0:ℝ) (9/4)) (hq : 0 ≤ Q)
    (hP : ∀ u ∈ Icc r d, prediction X (Count.inner (exp F.t) u) ≤ Q * (d/u)^p) :
    Paid (F.region z d) (F.site f)
      (F.mask r z f (shift z X) - F.mask d z f (shift z X))
      (transferCost P.A P.C p * Q * expense d) := by
  have hd' := h.positive.trans_le hr
  have hA := P.wall.pos
  have hC := P.field.positive
  let K := P.A*P.C*8^(9/4:ℝ)*2^p*Q*d^p
  have hK : 0 ≤ K := by unfold K; positivity
  have he : K * dyadicCost (9/4-p) * d^(9/4-p) = transferCost P.A P.C p * Q * expense d := by
    have hv : d^p * d^(9/4-p) = expense d := by
      rw [← rpow_add hd',expense,show p + (9/4-p) = 9/4 by ring]
    rw [← hv]
    unfold K transferCost
    ring
  rw [← he]
  refine Paid.dyadic h.positive hr (sub_pos.mpr hp.2) hK
    (fun w => F.mask w z f (shift z X)) ?_
  intro u v hu huv hv hh
  have hu' := h.positive.trans_le hu
  have hv' := hu'.trans_le huv
  have ht := term_le hp.1 hd' hu' hv' hh
  have h₁ := h.paid_step hu huv (by linarith only [hv,hd]) hf hx hs z
  refine (h₁.extend (F.region_mono z hv)).mono ?_
  calc
    _ ≤ P.A * (Q * (d/u)^p) * (expense (8*v) * P.C) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hP _ ⟨hu,huv.trans hv⟩)
        hA.le) (by unfold expense; positivity)
    _ = (P.A*Q*P.C) * ((d/u)^p * expense (8*v)) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ P.A*Q*P.C)).trans_eq
      (by unfold K; ring)

theorem Ready.paid_transfer (h : F.Ready P r) (hr : r ≤ d) (hd : 8*d ≤ 1)
    (hf : PositiveSource f B) (hx : IsBoundedObservable X)
    (hs : DependsOn X (box (Count.inner (exp F.t) r) : Set Site)) (z : Site)
    (hp : p ∈ Ico (0:ℝ) (9/4)) (hq : 0 ≤ Q)
    (hP : ∀ u ∈ Icc r d, prediction X (Count.inner (exp F.t) u) ≤ Q * (d/u)^p) :
    Paid (F.region z d) (F.site f) (F.mask r z f (shift z X))
      ((P.A + transferCost P.A P.C p)*Q) := by
  have hd' := h.positive.trans_le hr
  have hm := (expense_mem (v := d) ⟨hd',by linarith only [hd,hd']⟩).2
  have ht := transferCost_pos P.wall.pos P.field.positive hp.2
  have he := hP d ⟨hr,le_rfl⟩
  rw [div_self hd'.ne',one_rpow,mul_one] at he
  have h₀ := (h.paid_terminal hr hd hf hx hs z).mono (mul_le_mul_of_nonneg_left he P.wall.pos.le)
  have h₁ := (h.paid_change hr hd hf hx hs z hp hq hP).mono
    (mul_le_of_le_one_right (mul_nonneg ht.le hq) hm)
  exact (h₁.apply h₀).mono (le_of_eq (by ring))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Insertion.Frame
