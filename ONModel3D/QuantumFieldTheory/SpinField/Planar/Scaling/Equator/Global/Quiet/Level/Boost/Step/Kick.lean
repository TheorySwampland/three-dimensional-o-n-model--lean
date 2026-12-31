module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Boost.Step.Inner
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The correction to a finite product is localized in one fixed disk for every subdivision of a rapidity interval. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Boost

open Set Real Metric
open UniqueCFT.Geometry.Wedge
open UniqueCFT.Geometry.Pulse (plane shadow develop above below)

variable {a c h r u t s w : ℝ} {x y z : ℂ}

open Loop.Time hiding plane
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Entropy.PulseWord.Algebra
open UniqueCFT.Modular.Inclusion (Ground)
open Corner.Thin (Advance)
open scoped ENNReal

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {X : H} {V U : Motion H} {A B : Set ℂ}
    {τ : ℕ → ℝ} {ℱ : Filter Light.Index}

local notation "𝓜" => planeNet G.net

open Filter Fold Limit
open UniqueCFT.Modular (unitary_zero)
open scoped Topology
open UniqueCFT.Modular.Inclusion (Kinematics)

namespace Stride


/-- Time-zero phase on the original plane. Its first variation is
tested on the sourced vector alone. -/
structure Kick (G : Ground H) (X : H) where
  phase : ℝ → Motion H
  fixed : ∀ s A, IsOpen A → conjugate (phase s) (planeNet G.net A) = planeNet G.net A
  localizes : ∃ r : ℝ, ∀ s, op (phase s)⁻¹ ∈ planeNet G.net (ball 0 r)
  tangent : ∀ t : ℝ, Tendsto (fun n : ℕ =>
    n * dist (axis G (t/n) X) ((phase (t/n))⁻¹ X)) atTop (𝓝 0)

namespace Kick

variable (k : Kick G X)

def step (s : ℝ) : Motion H := k.phase s * axis G s

def run (t : ℝ) (n : ℕ) := k.step (t/n)^n

theorem span (K : Kinematics G) (s : ℝ) : Span G (k.step s) s := by
  refine span_iff.mpr ?_
  intro A B ha hb h
  rw [step,conjugate_mul]
  exact (conjugate_mono _ ((axis_carries K s) ha hb h)).trans_eq (k.fixed s B hb)

theorem back (K : Kinematics G) (s : ℝ) : Span G (k.step s)⁻¹ (-s) := by
  refine span_iff.mpr ?_
  intro A B ha hb h
  rw [step,mul_inv_rev,axis_inv,conjugate_mul]
  have he : conjugate (k.phase s)⁻¹ (𝓜 A) = 𝓜 A :=
    (congrArg (conjugate (k.phase s)⁻¹) (k.fixed s A ha).symm).trans (conjugate_inv _ _)
  rw [he]
  exact (axis_carries K (-s)) ha hb h

omit [CompleteSpace H] in
private theorem bound (m : ℕ) :
    dist ((U^m) X) X ≤ m * dist (U X) X := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ',Nat.cast_succ,add_mul,one_mul]
    change dist (U ((U^m) X)) X ≤ _
    exact (dist_triangle _ (U X) _).trans (by
      rw [U.isometry.dist_eq]
      exact add_le_add ih le_rfl)

theorem tendsto (t : ℝ) : Tendsto (fun n => k.run t n X) atTop (𝓝 X) := by
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) (k.tangent t)
  refine (bound (U := k.step (t/n)) n).trans_eq ?_
  change n * dist (k.phase _ (axis G _ X)) X = _
  conv_rhs =>
    change n * dist _ ((k.phase (t/n)).symm X)
    rw [← (k.phase (t/n)).isometry.dist_eq,LinearIsometryEquiv.apply_symm_apply]

theorem span_run (K : Kinematics G) (t : ℝ) {n : ℕ} (hn : 0 < n) :
    Span G (k.run t n) t := by
  have h := (k.span K (t/n)).pow n
  rw [mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hn.ne')] at h
  exact h

private theorem radius (K : Kinematics G) (hr : ∀ s, op (k.phase s)⁻¹ ∈ 𝓜 (ball 0 r))
    {m : ℕ} (hs : |(m:ℝ)*s| ≤ |t|) :
    op (axis G (m*s) * (k.step s ^ m)⁻¹) ∈ 𝓜 (ball 0 (reach t r)) := by
  induction m with
  | zero =>
    simpa only [Nat.cast_zero,zero_mul,axis,unitary_zero,pow_zero,inv_one,mul_one]
      using (show op (1 : Motion H) ∈ 𝓜 (ball 0 (reach t r)) from
        (𝓜 (ball 0 (reach t r))).one_mem)
  | succ m ih =>
    have hm : |(m:ℝ)*s| ≤ |t| := by
      refine le_trans ?_ hs
      rw [abs_mul,abs_mul,Nat.abs_cast,Nat.abs_cast]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.le_succ _)) (abs_nonneg _)
    have hh := into_ball (t := t) (s := m*s) (span_iff.mpr (fun ha hb => axis_carries K _ ha hb)) hm (hr s)
    have e : axis G (↑(m+1)*s) * (k.step s ^ (m+1))⁻¹ =
        axis G (m*s) * (k.phase s)⁻¹ * (axis G (m*s))⁻¹ *
          (axis G (m*s) * (k.step s ^ m)⁻¹) := by
      rw [Nat.cast_succ,add_mul,one_mul,axis_add,pow_succ,mul_inv_rev,step,mul_inv_rev]
      simp only [mul_assoc,mul_inv_cancel_left,inv_mul_cancel_left]
    have mul (v w : Motion H) : op (v*w) = op v * op w := rfl
    rw [e,mul]
    change op (axis G (m*s) * (k.phase s)⁻¹ * (axis G (m*s))⁻¹) ∈ _ at hh
    exact (𝓜 (ball 0 (reach t r))).mul_mem hh (ih hm)

theorem limit (K : Kinematics G) (p : Fold.Separates G X) (t : ℝ) :
    ∃ U, Pointwise (k.run t) U ∧ Fold.Near G X U (axis G t) ∧ Carries G U (boost (exp t)) := by
  obtain ⟨r,hr⟩ := k.localizes
  have hh : ∀ᶠ n in atTop, op (axis G t * (k.run t n)⁻¹) ∈ 𝓜 (ball 0 (reach t r)) := by
    filter_upwards [eventually_gt_atTop 0] with n hn
    have he : (n:ℝ)*(t/n) = t := mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hn.ne')
    have h := k.radius K hr (show |(n:ℝ)*(t/n)| ≤ |t| from (congrArg abs he).le)
    rw [he] at h
    exact h
  obtain ⟨U,hU,hu⟩ := inner_limit K p hh (k.tendsto t)
  exact ⟨U,hU,hu,hU.carries ((eventually_gt_atTop 0).mono
    fun _ hn => span_iff.mp (k.span_run K t hn))⟩

end Kick
end Stride

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Boost
end
