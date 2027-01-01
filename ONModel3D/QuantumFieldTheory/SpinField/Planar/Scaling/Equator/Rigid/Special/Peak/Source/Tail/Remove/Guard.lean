module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Tail.Remove.Leg
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Primitive
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! One primitive supplies all the guards in the annulus sum and both wall prices at the final cut. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Tail

open Filter MeasureTheory Real Set Critical NonGaussian
open Equator.Quiet.Profile
open Equator.Quiet.Profile.Insertion (Frame Rate Pricing PositiveSource CompactSource Edge cut cut_one cut_zero cut_mem)
open Equator.Quiet.Profile.Price (Paid Hole)
open QFTInfra.Foundation (Point radius)
open Stress.Fixed (Observable)
open Expansion (Series Schedule Segment Line affine raw adjusted weighted response)
open scoped Topology
open Stress.Fixed
open QFTInfra.LatticeMaximalCorrelation (shift)
open Equator.Quiet.Profile.Insertion (dyadic dyadicCost dyadicCost_ge)
open Outer (hole index)
open Band (Thin Guard Allow)
open scoped Classical

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {F : Frame} {B C D E K L M N R T H A q b d p a l r x u v w ε σ κ t : ℝ}
    {f g ω : Point 2 → ℝ} {z : Site} {P : Pricing F.ν B}
    {S : Schedule F.ν B}


namespace Remove

variable {X Y : Observable} {J W G R₀ : ℝ}

structure Watch (F : Frame) (a R ε : ℝ) : Prop where
  guard : ∀ k ∈ Icc (1/1000:ℝ) (hole R), Guard F k (Reference.scalar F a) (R^(2*ε))
  distant : Distant F R (Reference.scalar F a) (R^(-3+2*ε))
  final : prediction (Reference.scalar F a) (index F R) ≤ R^(-3+2*ε)

variable {c : ℝ}

structure Observer (F : Frame) (M c C q a R ε : ℝ) : Prop where
  physical : Primitive F.ν F.V (exp F.t) M c C q a F.A
  time : 10^8 ≤ exp F.t
  span : exp (-(c*M)) ≤ 1/100000
  far : 10^8 ≤ R
  upper : R ≤ exp (c*M)
  size : 0 < a
  positive : 0 ≤ C
  tiny : q ∈ Icc 0 ε
  absorb : C*10^33 ≤ R^ε

namespace Observer

variable (h : Observer F M c C q a R ε)

include h

theorem range (hu : u ∈ Icc (1/100000:ℝ) R) :
    u ∈ Icc (exp (-(c*M))) (exp (c*M)) := ⟨h.span.trans hu.1,hu.2.trans h.upper⟩

theorem read (hu : u ∈ Icc (1/100000:ℝ) R) :
    WallFilter.Reading F.ν (u*exp F.t/2) (Reference.scalar F a) :=
  (h.physical.reading u (h.range hu)).smul _

theorem fluctuation (hu : u ∈ Icc (1/100000:ℝ) R) :
    max (u^q) (u^(-q)) ≤ R^ε := by
  have hr : 1 ≤ R := by linarith only [h.far]
  have hp : 0 < u := by linarith only [hu.1]
  have hi : u⁻¹ ≤ R := by
    rw [inv_le_iff_one_le_mul₀ hp]
    nlinarith only [mul_le_mul hu.1 h.far (by norm_num) hp.le]
  rw [rpow_neg hp.le,← inv_rpow hp.le]
  exact max_le ((rpow_le_rpow hp.le hu.2 h.tiny.1).trans
    (rpow_le_rpow_of_exponent_le hr h.tiny.2))
    ((rpow_le_rpow (inv_nonneg.mpr hp.le) hi h.tiny.1).trans
      (rpow_le_rpow_of_exponent_le hr h.tiny.2))



theorem price (hu : u ∈ Icc (1/100000:ℝ) R) (hw : 0 ≤ w) (he : w ≤ 10^11*u) :
    prediction (Reference.scalar F a) ⌊u*exp F.t⌋₊ * w^3 ≤ R^(2*ε) := by
  have hp : 0 < u := by linarith only [hu.1]
  have hr : 0 < R := by linarith only [h.far]
  have ha := h.size
  have hc := h.positive
  have ht := h.physical.price u (h.range hu)
  rw [Reference.scalar,prediction_smul,abs_of_pos (inv_pos.mpr ha),← div_eq_inv_mul]
  calc
    _ ≤ C*(u^3)⁻¹*R^ε*(10^11*u)^3 := by
      refine mul_le_mul ?_ (pow_le_pow_left₀ hw he _) (by positivity) (by positivity)
      rw [div_le_iff₀ ha]
      exact ht.trans (le_trans
        (mul_le_mul_of_nonneg_left (h.fluctuation hu) (by positivity)) (by apply le_of_eq; ring))
    _ = C*10^33*R^ε := by field_simp
    _ ≤ R^ε * R^ε := mul_le_mul_of_nonneg_right h.absorb (by positivity)
    _ = R^(2*ε) := by rw [← rpow_add hr,two_mul]

theorem endpoint (hu : u ∈ Icc (1/100000:ℝ) R) (he : R ≤ 10^11*u) :
    prediction (Reference.scalar F a) ⌊u*exp F.t⌋₊ ≤ R^(-3+2*ε) := by
  have hr : 0 < R := by linarith only [h.far]
  rw [show -3+2*ε = 2*ε - (3:ℕ) by push_cast; ring,rpow_sub hr,rpow_natCast,
    le_div_iff₀ (by positivity)]
  exact h.price hu hr.le he

theorem watch : Watch F a R ε := by
  have hr := h.far
  have hu : R/100 ∈ Icc (1/100000:ℝ) R := by constructor <;> linarith only [hr]
  have hv : hole R/64 ∈ Icc (1/100000:ℝ) R := by
    unfold hole
    constructor <;> linarith only [hr]
  refine ⟨?_,⟨?_,?_,?_⟩,h.endpoint hv (by unfold hole; linarith only [hr])⟩
  · intro k hk
    have hi := hk.2
    unfold hole at hi
    have hp : k/64 ∈ Icc (1/100000:ℝ) R := by constructor <;> linarith only [hk.1,hi]
    have hb : 5 ≤ k/64*exp F.t :=
      le_trans (by norm_num) (mul_le_mul hp.1 h.time (by norm_num) (by linarith only [hp.1]))
    have hh := (h.read hp).mono (half_le_self (le_trans (by norm_num) hb))
    exact ⟨Nat.le_floor (by norm_num; exact hb),hh.bounded,hh.support,
      h.price hp (by positivity) (max_le (by linarith only [hk.1]) (by linarith only [hk.1]))⟩
  · intro O σ τ he
    exact congrArg (fun t : ℝ => a⁻¹*t) (h.physical.scalar.invariant O σ τ he)
  · rw [show R*exp F.t/200 = R/100*exp F.t/2 by ring]
    exact h.read hu
  · rw [wall,show R*exp F.t/100 = R/100*exp F.t by ring]
    exact h.endpoint hu (by linarith only [hr])

end Observer

end Remove

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Tail
end
