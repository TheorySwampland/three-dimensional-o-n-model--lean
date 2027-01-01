module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Sparse.Product
import Mathlib.Tactic.Linarith

/-! Compare with the unperturbed product outside a single ball, uniformly on the shell. -/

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


theorem compare (h : F.Near S C a q x l u v r 1 G f ω)
    (hB : 1 ≤ B) (hd : d ∈ Ioc (0:ℝ) 1)
    (hz : ‖F.position z‖ ∈ Icc r (2*r))
    (hv : ∀ y, ‖y‖ ≤ 6 → f y ≤ d)
    (hh : ∀ j : Site, ‖F.position j‖ ≤ 2*r → ∀ y, dist y (F.position j) ≤ 1 →
      |f y - f (F.position j)| ≤ d * dist y (F.position j)^S.σ) :
    let E := fun j => F.changeCost S.P S.T C S.K 1 S.σ a q x (δ*r) (S.μ*r) +
      B*S.P.magnetic*|F.correction (S.μ*r) j ω| * (δ*r)^(-(3/4:ℝ))
    let A := S.P.A * prediction F.A (Count.inner (exp F.t) (S.μ*r))
    |F.mean f (F.insert u 0 f ω * F.insert v z f ω) -
        F.mean f (F.mask (S.W*r) 0 f (F.interaction z))| ≤
      d * joinCost S.D (E 0) (E z) A (expense (8*(S.W*r))*S.P.C) 0 0 := by
  have hb : 34*(S.μ*r) ≤ 1 := by
    have hm := mul_le_mul_of_nonneg_right S.fraction.2 h.radius.1.le
    unfold δ at hm
    linarith only [hm,h.radius.2]
  have hk (j : Site) (hj : ‖F.position j‖ ≤ 2*r) (y) (hy : dist y (F.position j) ≤ 4) :
      f y ≤ d := by
    apply hv
    rw [← dist_zero_right]
    refine (dist_triangle y (F.position j) 0).trans ?_
    rw [dist_zero_right]
    linarith only [hj,hy,h.radius.2]
  have h₁ := restore h hB hd h.first (hk 0 h.at_origin) (hh 0 h.at_origin)
  have h₂ := restore h hB hd h.second (hk z hz.2) (hh z hz.2)
  obtain ⟨y,hy,-⟩ := trial hB h.source hd (hk 0 h.at_origin) (hh 0 h.at_origin) hb
  have hbd := mul_le_mul_of_nonneg_right S.fraction.2 h.radius.1.le
  have hw := mul_le_mul_of_nonneg_right S.wide.2 h.radius.1.le
  have hb₀ := h.ready.extend h.range.1 (by linarith only [hb])
  have ht := h.start_point.prepared
  have h₃ (j : Site) := (hb₀.paid_terminal le_rfl hb₀.small h.source ht.scalar.bounded
    ht.inner_scalar j).extend (F.region_mono j hbd)

  have hj := together hb₀ h.frame_ready.small hy ht.scalar.bounded ht.scalar.bounded
    ht.inner_scalar ht.inner_scalar z
    (by unfold δ at hbd; linarith only [hbd,hz.1,h.radius.1])
    (by linarith only [h.range.2,hw,hz.2,h.radius.1])
  have heq : shift 0 F.A * shift z F.A = F.interaction z := by
    rw [shift_zero,mul_comm,Frame.interaction]
  rw [heq,mul_assoc d] at hj
  exact product (h.separated hz.1) h₁ h₂ (h₃ 0) (h₃ z) hj hd

end Sparse

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment
