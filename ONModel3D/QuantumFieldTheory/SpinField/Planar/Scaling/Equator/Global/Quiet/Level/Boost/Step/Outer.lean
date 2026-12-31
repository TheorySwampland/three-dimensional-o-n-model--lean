module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Boost.Step.Kick
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Two compact cutoffs identical on a sufficiently large ball have identical action on the observables of any prescribed smaller ball. -/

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
open scoped Topology
open UniqueCFT.Modular.Inclusion (Kinematics)

namespace Stride

variable {Y : H} {k : Kick G X} {l : Kick G Y} {m n : ℕ}

def Agree (U V : Motion H) (M : VonNeumannAlgebra H) : Prop :=
  ∀ P ∈ M, U.conjStarAlgEquiv P = V.conjStarAlgEquiv P

theorem Agree.symm {M : VonNeumannAlgebra H} (h : Agree U V M) : Agree V U M :=
  fun _ hp => (h _ hp).symm

theorem Agree.limit {M : VonNeumannAlgebra H} {W Z : ℕ → Motion H}
    (h : ∀ᶠ n in atTop, Agree (W n) (Z n) M) (p : Pointwise W U) (q : Pointwise Z V) :
    Agree U V M := by
  intro P hp
  ext x
  exact tendsto_nhds_unique ((p.conj P x).congr' (h.mono fun _ hn =>
    DFunLike.congr_fun (hn P hp) x)) (q.conj P x)

theorem Agree.mul {M N : VonNeumannAlgebra H} {W Z : Motion H}
    (h : Agree U V M) (p : Agree W Z N) (q : conjugate W N ≤ M) :
    Agree (U*W) (V*Z) N := by
  intro P hp
  have hQ : W.conjStarAlgEquiv P ∈ M :=
    q (by rw [mem_conjugate,StarAlgEquiv.symm_apply_apply]; exact hp)
  change U.conjStarAlgEquiv (W.conjStarAlgEquiv P) =
    V.conjStarAlgEquiv (Z.conjStarAlgEquiv P)
  rw [h _ hQ,p P hp]

private theorem subtime {s : ℝ} (h : (n:ℝ)*s = t) (hm : m ≤ n) : |(m:ℝ)*s| ≤ |t| := by
  rw [← h,abs_mul,abs_mul,Nat.abs_cast,Nat.abs_cast]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hm) (abs_nonneg _)

theorem Agree.pow (p : Span G U s) (h : (n:ℝ)*s = t)
    (g : Agree U V (𝓜 (ball 0 (reach t r)))) (hm : m ≤ n) :
    Agree (U^m) (V^m) (𝓜 (ball 0 r)) := by
  induction m with
  | zero => rw [pow_zero,pow_zero]; exact fun _ _ => rfl
  | succ m ih =>
    have hl := Nat.le_of_succ_le hm
    rw [pow_succ',pow_succ']
    exact g.mul (ih hl) ((p.pow m).ball (subtime h hl) r)

def Common (k : Kick G X) (l : Kick G Y) (R : ℝ) :=
  ∀ s, Agree (k.phase s) (l.phase s) (𝓜 (ball 0 R)) ∧
    Agree (k.phase s)⁻¹ (l.phase s)⁻¹ (𝓜 (ball 0 R))

theorem step_agree (K : Kinematics G) (hs : |s| ≤ |t|) (hr : 0 < r)
    (h : Common k l (reach t r)) :
    Agree (k.step s) (l.step s) (𝓜 (ball 0 r)) ∧
    Agree (k.step s)⁻¹ (l.step s)⁻¹ (𝓜 (ball 0 r)) := by
  have he : Agree (axis G s) (axis G s) (𝓜 (ball 0 r)) := fun _ _ => rfl
  refine ⟨(h s).1.mul he ((span_iff.mpr (fun ha hb => axis_carries K _ ha hb)).ball hs r),?_⟩
  rw [Kick.step,Kick.step,mul_inv_rev,mul_inv_rev]
  intro P hp
  have hu : r ≤ exp |t| * r :=
    le_mul_of_one_le_left hr.le (Real.one_le_exp_iff.mpr (abs_nonneg _))
  have hb := UniqueCFT.Entropy.Pulse.planeNet_monotone G.net
    (show ball (0:ℂ) r ⊆ ball 0 (reach t r) from ball_subset_ball (by unfold reach; linarith only [hr,hu])) hp
  exact congrArg ((axis G s)⁻¹).conjStarAlgEquiv ((h s).2 P hb)

theorem run_agree (K : Kinematics G) (hr : 0 < r) (hn : 0 < n)
    (h : Common k l (reach t (reach t r))) :
    Agree (k.run t n) (l.run t n) (𝓜 (ball 0 r)) ∧
    Agree (k.run t n)⁻¹ (l.run t n)⁻¹ (𝓜 (ball 0 r)) := by
  have he : (n:ℝ)*(t/n) = t := mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hn.ne')
  have hs : |t/n| ≤ |t| := by simpa using subtime he hn
  obtain ⟨hp,hq⟩ := step_agree K hs (show 0 < reach t r by unfold reach; exact mul_pos (by norm_num) (mul_pos (exp_pos _) hr)) h
  refine ⟨Agree.pow (k.span K _) he hp le_rfl,?_⟩
  rw [Kick.run,Kick.run,← inv_pow,← inv_pow]
  have hd : (n:ℝ)*(-(t/n)) = -t := by rw [mul_neg,he]
  have hh : reach (-t) r = reach t r := by simp [reach]
  exact Agree.pow (k.back K _) hd (by rwa [hh]) le_rfl

end Stride

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Boost
end
