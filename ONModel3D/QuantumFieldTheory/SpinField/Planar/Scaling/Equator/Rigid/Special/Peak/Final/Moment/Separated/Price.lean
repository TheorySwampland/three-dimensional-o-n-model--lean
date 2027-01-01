module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Separated.Unscaled
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The error from replacing the marks and the centered core both retain the required power after paying for the amplitude and the length counterterms. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment.Separated

open Filter Real Set Stress.Fixed Critical NonGaussian MeasureTheory
open Equator.Quiet.Profile
open Equator.Quiet.Profile.Insertion (Frame PositiveSource CompactSource)
open QFTInfra.Foundation (Point)
open QFTInfra.LatticeMaximalCorrelation (shift)
open Source.Tail
open Price (Hole Paid)

variable {F : Frame} {X Y : Observable} {f g : Point 2 → ℝ}
    {z j : Site} {A B C D J K L M P R k u v w : ℝ}
open Stress.Fixed.Construction
open Gap.Infinity (reduced)
open Source.Tail.Outer (hole index)
variable {r : ℝ} {ν : Mesh.Grid.Law}
variable {a p α δ t E T U V H : ℝ}
open Asymmetric (vacuum)
open Source.Expansion renaming raw → rawValue
open Equator.Quiet.Profile.Insertion.Frame (Shell)
open Source.Tail.Remove (Observer Watch)
open Source.Lattice (siteAt)
open Asymmetric (Decay)
variable {G : Primitive.Control} {S : Shell F.ν B G} {l q m σ : ℝ}
    {ω : Point 2 → ℝ} {c : Point 2}

theorem unscaled (hc : Core F z j f A B C D J K r p)
    (ht : 0 < T) (hT : Gap.Compact.ProductControl F.ν T)
    (hs : IsScalarProbe F.A)
    (hh : Holes F z (hole r) (a*r^(-3+2*δ))) (hU : Price.Rate U)
    (hpair : F.Pairing f z (r/10^7) (r/10^7) E) (he : 0 ≤ E) (hl : 0 ≤ L)
    (ha : 0 < a) (hH : 1 ≤ H) (hd : δ ∈ Ioc (0:ℝ) (1/30)) (hp : 1+6*δ ≤ p)
    (hx : Paid (F.region 0 (r/10^7)) (F.site f) (F.mask (hole r) 0 f F.A)
      (U*(a*r^(-3+2*δ))))
    (hy : Paid (F.region z (r/10^7)) (F.site f) (F.mask (hole r) z f (shift z F.A))
      (U*(a*r^(-3+2*δ))))
    (hx' : Paid (F.region 0 (r/10^7)) (F.site f) (X-F.mask (hole r) 0 f F.A)
      (L*H*a*(A*r^(-(17/4:ℝ)))*r^δ))
    (hy' : Paid (F.region z (r/10^7)) (F.site f) (Y-F.mask (hole r) z f (shift z F.A))
      (L*H*a*(A*r^(-(17/4:ℝ)))*r^δ)) :
    |F.mean f (X*Y)-vacuum F z| ≤ combined T U D J K E L *
      A^(C+2)*a^2*H^2*r^(-7-δ) := by
  have hA := hc.sparse.amp
  have h₁ := (perturb hpair hx hy hx' hy').trans (loss he hU.pos.le hl hH hA hc.layout.one ha
    (by linarith only [hd.2] : δ ≤ 1/20) hd.1)
  have h₂ := hc.masked hT ht hU hh hs (by linarith only [hd.2] : 1+6*δ ≤ 5/4) hp
  have hr := zero_lt_one.trans_le hc.layout.one
  have hcost := expense_pos ht hU.pos (zero_lt_one.trans_le hc.sparse.cost)
    (show 0 < J by linarith only [hc.ratio]) (zero_lt_one.trans_le hc.charge)
  have h₂' := mul_le_mul_of_nonneg_left (masked_power (a := a) hd.1 hc.layout.one)
    (show 0 ≤ expense T U D J K * A^C by positivity)
  let X₀ := a^2*H^2*r^(-7-δ)
  have h₃ : 0 ≤ X₀ := by unfold X₀; positivity
  have hu := le_mul_of_one_le_right
    (show 0 ≤ expense T U D J K * A^C * (a^2*r^(-7-δ)) by positivity) (one_le_pow₀ hH (n := 2))
  refine le_trans (amount (α := (E+1)*L*(L+2*U)*X₀) (β := expense T U D J K*X₀)
    hA (h₁.trans_eq ?_) (h₂.trans ?_) hc.order) ?_
  · unfold X₀
    ring
  · refine le_trans ?_ (h₂'.trans (hu.trans_eq ?_))
    · exact le_of_eq (by ring)
    unfold X₀
    ring
  refine le_trans ?_ (show ((E+1)*L*(L+2*U)+expense T U D J K) * (A^(C+2)*X₀) ≤ _ from ?_)
  · exact le_of_eq (by ring)
  have hh' : (E+1)*L*(L+2*U)+expense T U D J K ≤ combined T U D J K E L := by
    unfold combined
    linarith
  exact (mul_le_mul_of_nonneg_right hh' (by positivity : 0 ≤ A^(C+2)*X₀)).trans_eq
    (by unfold X₀; ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment.Separated
end
