module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Stamp.Compact
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The smaller physical cutoff is admissible in the moving unit.
Its inverse power also dominates the exponentially small aperture
error of either reading. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment.Stamp

open Real Set Metric Critical NonGaussian Stress.Fixed MeasureTheory Filter
open Equator.Quiet.Profile (Primitive)
open Equator.Quiet.Profile.Insertion (Frame cut cut_zero cut_smooth cut_compact CompactSource PositiveSource)
open Equator.Quiet.Profile.Insertion.Frame (Shell)
open QFTInfra.Foundation (Point radius)
open Source.Lattice (Window)
open Source.Insertion (drive driveTest)
open scoped Topology

variable {ν : Construction.Mesh.Grid.Law} {G : Primitive.Control}
    {F : Frame} {w : Window} {A B C D K R L m a q p l M H ρ : ℝ}
    {Y : Shell F.ν A G} {ω f g : Point 2 → ℝ} {c x y z : Point 2}

open Moment.Chart (plain amplitude tail amplitude_pos amplitude_le tail_mem)
open Moment.Trial (SourceData Length Budget)
open Source.Expansion (affine)

open Source.Tail (Mixture Patch)
open Offset (widen)
variable {J : Site → ℝ} {v : ℝ} {i : Fin 3}

variable {T e ε P d κ : ℝ} {n : ℕ} {r : Rates}

variable {μ σ Λ C₀ δ : ℝ}

open Selection.Speed (spacing)
open Stress.Fixed.Construction.Response (mesh mesh_val)
variable {S : LatticeFamily} {p₀ : RealTest}
    {hν : IsFreeBoundaryState betaChi ν} {hS : IsRawField S} {hp : p₀ ≠ 0}
    {s : Scene hν hS hp} {O : Set (FieldLaw 2)} {j : Peak.Sample}

variable {Y₀ : Shell ν A G} {N : ℝ}

variable {U V X Z : ℝ}

variable {ℓ : ℝ}

theorem truncation (hB : B ∈ Icc (1/2:ℝ) 10) (hl : 10^4 ≤ ℓ)
    (hu : ℓ^2 ≤ L) (hy : ‖y‖ ≤ ℓ/10^4) :
    1000 ≤ ℓ/B ∧ (ℓ/B)^2 ≤ 4*L ∧ ‖y‖ ≤ ℓ/B/1000 := by
  have hb : 0 < B := by linarith only [hB.1]
  have hp : 0 ≤ ℓ := by linarith only [hl]
  have hh := div_le_div_of_nonneg_left hp (show (0:ℝ)<1/2 by norm_num) hB.1
  have hi := div_le_div_of_nonneg_left hp hb hB.2
  refine ⟨by linarith only [hl,hi],?_,by linarith only [hi,hy]⟩
  have hd := pow_le_pow_left₀ (div_nonneg hp hb.le) hh 2
  linarith only [hd,hu]

theorem cut_error (h : Range B 1 L c x d) (he : 0 < ε) (hc : 1 ≤ C)
    (hl : 1 ≤ ℓ) (hu : ℓ^2 ≤ L) (n : ℕ) (a : ℝ) :
    exp (-(exponent n ε*d))*a^2 ≤ a^2*L^C/ℓ^n := by
  have hd := (abs_nonneg _).trans h.small
  have hh := ((le_self_pow₀ hl (by decide : (2:ℕ) ≠ 0)).trans hu)
  have hp := (log_le_iff_le_exp (zero_lt_one.trans_le h.size)).mp h.wide
  have hs := pow_le_pow_left₀ (zero_le_one.trans hl) (hh.trans hp) n
  have ht : exp (-(exponent n ε*d))*ℓ^n ≤ 1 := by
    refine (mul_le_mul_of_nonneg_left hs (exp_pos _).le).trans ?_
    rw [← exp_natCast_mul,← exp_add,exp_le_one_iff,exponent]
    linarith only [hd,mul_nonneg he.le hd]
  rw [le_div_iff₀ (pow_pos (zero_lt_one.trans_le hl) _),mul_comm _ (a^2),mul_assoc]
  exact mul_le_mul_of_nonneg_left (ht.trans (one_le_rpow h.size (zero_le_one.trans hc)))
    (sq_nonneg _)

def trimmedPrice (K : ℝ) (n : ℕ) := K*factor 10*10^n + 2

theorem trimmed_price (hK : 1 ≤ K) (n : ℕ) : 1 ≤ trimmedPrice K n := by
  have hf := factor_pos (by norm_num : (0:ℝ)<10)
  have hk := zero_lt_one.trans_le hK
  unfold trimmedPrice
  linarith only [show 0 ≤ K*factor 10*10^n by positivity]

theorem cut_cost (hB : B ∈ Icc (1/2:ℝ) 10) (hl : 1 ≤ ℓ)
    (hL : 1 ≤ L) (hK : 1 ≤ K) (hp : 0 < P) (hp' : 4*P ≤ 1)
    (h : |B^2*U| ≤ K*(Unit.total a B P)^2*L^C/(ℓ/B)^n) :
    |U| ≤ K*factor 10*10^n*a^2*L^C/ℓ^n := by
  have hb : 0 < B := by linarith only [hB.1]
  have hℓ := zero_lt_one.trans_le hl
  have h₁ := zero_lt_one.trans_le hK
  have h₂ := zero_lt_one.trans_le hL
  have hf := factor_pos (by norm_num : (0:ℝ)<10)
  rw [mul_div_assoc] at h
  refine (compact hp hp' hK hb ⟨by linarith only [hB.1],hB.2⟩
    (by positivity) h).trans ?_
  rw [div_pow,div_div_eq_mul_div,← mul_div_assoc,div_le_div_iff_of_pos_right (by positivity)]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hb.le hB.2 n) (by positivity)) (sq_nonneg a))
    (rpow_nonneg h₂.le C))
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment.Stamp
end
