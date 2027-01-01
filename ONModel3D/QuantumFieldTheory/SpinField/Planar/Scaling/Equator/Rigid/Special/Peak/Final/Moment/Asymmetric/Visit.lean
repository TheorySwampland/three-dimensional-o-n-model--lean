module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Asymmetric.Context
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Enlarge the coefficient once to absorb the transfer threshold
and the costs of the two scalar observations. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment.Asymmetric

open Real Set Stress.Fixed Critical NonGaussian MeasureTheory
open Equator.Quiet.Profile
open Equator.Quiet.Profile.Insertion (Frame PositiveSource CompactSource)
open Equator.Quiet.Profile.Insertion.Frame (Shell)
open QFTInfra.Foundation (Point)
open QFTInfra.LatticeMaximalCorrelation (shift)
open Source.Lattice (Window)
open Source.Cloud (leg)
open Source.Insertion (cov)

variable {ν : Construction.Mesh.Grid.Law} {F : Frame} {G : Primitive.Control}
    {A B M a q p D l m e K C δ R u v σ d H : ℝ} {w : Window} {c : Point 2}
    {z : Site} {f g ω : Point 2 → ℝ}

open Source.Tail
open Equator.Quiet.Profile.Price (Paid)
variable {X Y Z : Observable} {t k s J L P : ℝ}
    {n i j : ℕ}

open Source.Tail.Outer (field hole index region blank_commute)
open Source.Tail.Center (extra signal)
variable {W : ℝ}

open Moment.Unit (frame pull)
open Source.Tail.Band (Allow)
variable {U T : ℝ}

variable {V : ℝ}

open Gap.Infinity (reduced reduced_bounded pairing_average mean_average shift_scalar)
variable {I O b r : ℝ} {g₀ : Point 2 → ℝ}

open Source.Lattice (siteAt)
open Source.Tail.Band (Guard fits)
open Equator.Quiet.Profile.Insertion (cut cut_one cut_zero cut_mem)
open QFTInfra.LatticeMaximalCorrelation (shift_zero)
variable {f₀ : Point 2 → ℝ} {α β δ₀ η θ : ℝ}

open Fee (masked)
open Source.Reference (scalar)
open Source.Tail.Remove (Watch Observer Charged)
variable {S : Shell F.ν B G} {ε δ' p' r₀ N Q : ℝ}

theorem visit {S : Shell ν B G} {h : Rule S} (hb : 1 ≤ B) (he : Excess h ε) :
    ∃ C ≥ (1:ℝ), ∃ K ≥ (1:ℝ), ∃ e > (0:ℝ), ∃ N : ℝ, Valid h ε C K e N := by
  obtain ⟨T,hT,ht⟩ := limit he
  let C := 11*h.E
  have hc : h.E ≤ C := by unfold C; linarith only [h.E_pos]
  let K := max (T^11) (max (10^16*T) (max (10^12*h.W*T) (10^12*h.N*T)))
  have h₁ : T^11 ≤ K := le_max_left ..
  have h₂ : 10^16*T ≤ K := le_max_of_le_right (le_max_left ..)
  have h₃ : 10^12*h.W*T ≤ K := le_max_of_le_right (le_max_of_le_right (le_max_left ..))
  have h₄ : 10^12*h.N*T ≤ K := le_max_of_le_right (le_max_of_le_right (le_max_right ..))
  have hk := (one_le_pow₀ hT).trans h₁
  let e := min h.b ε
  obtain ⟨N,hn⟩ := Fee.late S h.opening.unit.1 h.allow hb h.opening h.cost
    ⟨he.small.1,he.small.2.trans (by norm_num)⟩ (max h.T (max h.W h.N))
  refine ⟨C,h.E_pos.trans hc,K,hk,e,lt_min h.opening.unit.1 he.small.1,N,?_⟩
  intro F hF w M a q p D l hp hM hP hu A hA
  subst ν
  obtain ⟨hy,hz⟩ := hn F rfl hM hP (hu.trans (min_le_left ..)) (hp.2.trans (min_le_right ..))
  have hv := zero_lt_one.trans_le hA
  have hi := max_le_iff.mp hz
  have hj := max_le_iff.mp hi.2
  have hpow := rpow_le_rpow_of_exponent_le hA hc
  have hh {x : ℝ} (hx : x*T ≤ K) : x*(T*A^h.E) ≤ K*A^C := by
    rw [← mul_assoc]
    exact mul_le_mul hx hpow (by positivity) (zero_le_one.trans hk)
  refine ⟨T*A^h.E,h,hy,ht A hA,hi.1,hj.1,hj.2,?_,hh h₃,hh h₄,hh h₂⟩
  rw [mul_pow,← rpow_natCast (A^h.E),← rpow_mul hv.le]
  push_cast
  rw [mul_comm h.E]
  exact mul_le_mul_of_nonneg_right h₁ (rpow_nonneg hv.le _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment.Asymmetric
end
