module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Sparse.Join
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Tail.Band.Source
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Use the volume estimate once the common aperture reaches a fixed macroscopic size. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment

open Real Set Stress.Fixed NonGaussian
open Equator.Quiet.Profile
open Equator.Quiet.Profile.Insertion
open Equator.Quiet.Profile.Insertion.Frame
open Equator.Quiet.Profile.Price (Paid Packing Hole)
open QFTInfra.Foundation (Point)
open QFTInfra.LatticeMaximalCorrelation (shift shift_zero)
open Rigid.Special.Source.Distant (Dose trial)
open Rigid.Special.Source.Insertion (mean_sub)
open Frame.Shell (δ)

namespace Sparse

variable {F : Frame} {g : Primitive.Control} {B d r u v w b M C a q l σ K H G x : ℝ}
    {z : Site} {f k ω : Point 2 → ℝ} {P : Pricing F.ν B} {T : Rate F.ν}
    {S : Shell F.ν B g} {p p' : Hole}



theorem large {R L : ℝ} (hp : F.Fits p u) (hq : F.Fits p' u)
    (hu : 0 < u) (ht : 0 ≤ F.t) (hρ : F.ρ ∈ Ioc (0:ℝ) 1)
    (hl : 1 ≤ F.ρ * exp F.t) (hm₀ : F.ρ ≤ v)
    (hf : PositiveSource f B) (hw₀ : Price.Rate C)
    (hB : 1 ≤ B) (h : Source.Tail.Band.Allow F.ν B L)
    (hR : 1 ≤ R) (hv₁ : v ≤ 2*R) (hd : d ∈ Ioc (0:ℝ) 1)
    (hd' : d*R^3 ≤ 1) (hh : ∀ x, dist x (F.position p.x) ≤ 4*v → f x ≤ d)
    (ha : 8*u ≤ dist (F.position p.x) (F.position p'.x))
    (hc : dist (F.position p.x) (F.position p'.x) + 4*u ≤ v) :
    Paid (F.region p.x v) (F.site f)
      (F.mask u p.x f p.value * F.mask u p'.x f p'.value - F.mask v p.x f (p.value * p'.value))
      (C * p.charge * (C * p'.charge) * (d*(L*R^3))) := by
  have hv : u ≤ v := by linarith only [hu,ha,hc]
  let g := F.between u v p.x p'.x f
  have hg : PositiveSource g B := (hf.band F p.x hu hv).blank F u p'.x
  have hr : 0 < d*R^3 := mul_pos hd.1 (pow_pos (zero_lt_one.trans_le hR) _)
  have he (x) (hx : g x ≠ 0) : dist x (F.position p.x) ≤ 4*v := by
    by_contra! he
    have h₀ := Frame.band_zero (f := f) hu hv (Or.inr he.le)
    exact hx (by rw [show g = F.blank u p'.x (F.band u v p.x f) from rfl,
      Frame.blank,Pi.sub_apply,Frame.removed,h₀,zero_mul,sub_zero])
  refine combine hp hq hu hρ.1 hl hm₀ hf hw₀ ?_ ha hc
  intro D hD
  rw [show d*(L*R^3) = L*(d*R^3) by ring]
  refine h rfl ht hρ (hf.blank F v p.x) hg.toCompactSource hg.nonneg R hR _
    ⟨hr,hd'⟩ ?_ p.x (fun x hx => by linarith only [he x hx,hv₁]) D
    ((hp.between_cover hq hu hv f).mono hD)
  intro x
  have hx : g x ≤ d := by
    by_cases h₀ : g x = 0
    · exact h₀.trans_le hd.1.le
    exact (Frame.blank_le (hf.band F p.x hu hv).nonneg F u p'.x x).trans
      ((Source.Tail.Band.upper hf F p.x u v x).trans (hh x (he x h₀)))
  exact (mul_le_mul_of_nonneg_left hx (pow_nonneg (zero_le_one.trans hR) 3)).trans
    ((mul_comm _ _).trans_le (le_mul_of_one_le_left hr.le hB))

end Sparse

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment
