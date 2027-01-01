module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Distant.Read.Numeric
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Retain the actual magnetic normalization in the site sum. Every
nonzero term is supported in the outer cutoff and carries exactly
one power of distance. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment.Field

open Real Set Metric Critical NonGaussian Stress.Fixed MeasureTheory
open Equator.Quiet.Profile
open Equator.Quiet.Profile.Insertion (Frame cut PositiveSource)
open Equator.Quiet.Profile.Insertion.Frame (Shell)
open Source.Lattice (Window)
open QFTInfra.Foundation (Point)

variable {ν : Construction.Mesh.Grid.Law} {F : Frame} {w : Window}
    {A B L ρ K M a δ ε t : ℝ} {x y c : Point 2} {f g ω : Point 2 → ℝ}
    {G : Primitive.Control}

variable {H M' d m r b k σ : ℝ} {z : Site}

variable {S : Shell F.ν A G} {q p D l U X α e : ℝ} {ω' : Point 2 → ℝ}
open Scale (signal)

variable {R T N n P Z J E V : ℝ}

variable {C φ η : ℝ} {mode : Endpoint.Mode}
open Source.Distant (proximity)
open Scale (thin)

open Source.Insertion (coefficient)
open Source.Distant (bulk bulk_pos)
open Equator.Quiet.Profile.Insertion (cut_mem cut_zero)
variable {j : Site → ℝ} {i : Fin 3}

def term (F : Frame) (w : Window) (a : ℝ) (f ω : Point 2 → ℝ) (j : Site → ℝ)
    (i : Fin 3) (mode : Endpoint.Mode) (z : Site) :=
  j z * coefficient F w.a w.L i z * Endpoint.pair F a w.u w.v z f ω mode

theorem support (hw : 0 < w.L) (h : term F w a f ω j i mode z ≠ 0) :
    j z ≠ 0 ∧ ‖F.position z‖ ≤ 4*w.L := by
  refine ⟨left_ne_zero_of_mul (left_ne_zero_of_mul h),?_⟩
  by_contra! hn
  exact h (by simp only [term,Source.Insertion.coefficient,cut_zero hw hn.le,mul_zero,zero_mul])

theorem factor (h : Endpoint.Bound F mode j)
    (hz : ‖F.position z‖ = k) :
    |term F w a f ω j i mode z| ≤ bulk F * (k * (Endpoint.factor F mode z *
      |Endpoint.pair F a w.u w.v z f ω mode|)) := by
  have he : |F.position z i| ≤ k := by
    rw [← hz]
    simpa only [Real.norm_eq_abs] using norm_le_pi_norm (F.position z) i
  have ha := cut_mem w.a (F.position z)
  have hl := cut_mem w.L (F.position z)
  have hu : |coefficient F w.a w.L i z| ≤ bulk F * k := by
    rw [Source.Insertion.coefficient,abs_mul]
    change |bulk F * cut w.L (F.position z) * (1-cut w.a (F.position z))| * _ ≤ _
    rw [abs_of_nonneg (mul_nonneg (mul_nonneg (bulk_pos F).le hl.1)
      (sub_nonneg.mpr ha.2))]
    exact mul_le_mul
      ((mul_le_of_le_one_right (mul_nonneg (bulk_pos F).le hl.1) (sub_le_self _ ha.1)).trans
        (mul_le_of_le_one_right (bulk_pos F).le hl.2)) he (abs_nonneg _) (bulk_pos F).le
  rw [term,abs_mul,abs_mul]
  exact (mul_le_mul_of_nonneg_right (mul_le_mul (h z) hu (abs_nonneg _)
    ((abs_nonneg _).trans (h z))) (abs_nonneg _)).trans_eq (by ring)

theorem View.long_term (v : View F S w M a q p D l b U δ K ρ L m c x ω g ω' t φ N V T Z C z k P)
    (hx : depth x*L*depth c ≤ P) (hρ : ρ⁻¹ ≤ P) (hj : Endpoint.Bound F mode j)
    (i : Fin 3) :
    |term F w a (total F w ω g t) ω' j i mode z| ≤
      C * bulk F * k^(-3-δ) := by
  have hc := v.setup.budget.high
  have he : (ρ⁻¹)^2 ≤ k :=
    (pow_le_pow_left₀ (inv_pos.mpr v.data.range.unit.1).le hρ 2).trans
      ((le_mul_of_one_le_left (sq_nonneg _) (by norm_num : (1:ℝ) ≤ 4)).trans
        ((v.room.size (by decide : 2 ≤ 8)).trans v.room.small_le))
  refine (factor hj v.distance).trans ?_
  refine (mul_le_mul_of_nonneg_left
    ((mul_le_mul_of_nonneg_left (v.long hx mode) v.room.positive.le).trans
      (long_le hc v.data.range.unit v.setup.small.1 v.room.magnitude he)) (bulk_pos F).le).trans_eq ?_
  ring

theorem View.outer_term (v : View F S w M a q p D l b U δ K ρ L m c x ω g ω' t φ N V T Z C z k P)
    (hg : Test 1 x g) (hj : ∀ z, |j z| ≤ 1) (i : Fin 3) :
    |term F w a (total F w ω g t) ω' j i (false,false) z| ≤
      overall C N ρ (depth x) * bulk F * (proximity F x z)^(-3-δ) := by
  have he : Endpoint.Bound F (false,false) j := hj
  have hc := v.setup.budget.high
  have hi : 1 ≤ proximity F x z :=
    le_min (v.room.magnitude.trans_eq v.distance.symm) (le_add_of_nonneg_right dist_nonneg)
  have hk : proximity F x z ≤ k := (min_le_left ..).trans_eq v.distance
  refine (factor he v.distance).trans ?_
  rw [show Endpoint.factor F (false,false) z = 1 by rfl,one_mul]
  rw [mul_right_comm (overall ..),mul_comm _ (bulk F)]
  apply mul_le_mul_of_nonneg_left _ (bulk_pos F).le
  rcases le_total k (4*N*depth x) with hs|hs
  · exact (mul_le_mul_of_nonneg_left (v.middle hg) v.room.positive.le).trans
      (inner_le hc v.setup.floor v.data.range.unit v.setup.small (depth_one x) hi hk hs)
  exact (mul_le_mul_of_nonneg_left (v.remote hg hs) v.room.positive.le).trans
    (outer_le hc v.setup.floor v.data.range.unit v.setup.small (depth_one x) hi hk)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment.Field
end
