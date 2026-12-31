module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Annulus
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Any spectral channel strictly above the magnetic resonance is locally integrable, including all nilpotent corrections. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Insertion


open Filter MeasureTheory Finset
open UniqueCFT.Rigidity.Profile (Vector)
open scoped Topology

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {r q : ℝ} {G : Vector → E} {T : E →L[ℝ] E}

theorem shell_summable (hr : 0 < r) (hq : 0 ≤ q) (hl : r^3*q < 1)
    (hg : ContinuousOn G {x | x ≠ 0}) (hs : ∀ x ≠ 0, G (r • x) = T (G x))
    {m : ℕ} (hm : ∀ x ≠ 0, ((T - q • 1)^m) (G x) = 0) :
    Summable (shellNorm r G) := by
  induction m generalizing G with
  | zero =>
    have he : shellNorm r G = 0 := by
      funext n
      unfold shellNorm
      exact setIntegral_eq_zero_of_forall_eq_zero fun x hx => by
        have hz := hm x (shell_ne hr hx)
        rw [pow_zero,one_apply_eq_self] at hz
        rw [hz,norm_zero]
    rw [he]
    exact summable_zero
  | succ m ih =>
    let A := T - q • 1
    let F (x : Vector) := A (G x)
    have hf : ContinuousOn F {x | x ≠ 0} := A.continuous.comp_continuousOn hg
    have h₁ (x : Vector) (hx : x ≠ 0) : F (r • x) = T (F x) := by
      dsimp only [F,A]
      rw [hs x hx,_root_.sub_apply,_root_.sub_apply,_root_.smul_apply,
        _root_.smul_apply,one_apply_eq_self,one_apply_eq_self,map_sub,map_smul]
    have h₂ (x : Vector) (hx : x ≠ 0) : (A^m) (F x) = 0 := by
      have ht := hm x hx
      rw [pow_succ] at ht
      exact ht
    have h₃ (x : Vector) (hx : x ≠ 0) : G (r • x) = q • G x + F x := by
      dsimp only [F,A]
      rw [hs x hx,_root_.sub_apply,_root_.smul_apply,one_apply_eq_self,add_sub_cancel]
    exact summable_step hl (fun _ => (shell_nonneg _))
      (g := fun n => r^3 * shellNorm r F n) (fun _ => mul_nonneg (by positivity) (shell_nonneg _))
      ((ih hf h₁ h₂).mul_left _) (shell_bound hr hq hg hf h₃)

def puncture (ε : ℝ) := {x : Vector | 0 < ‖x‖ ∧ ‖x‖ < ε}

theorem local_channel (hr : r ∈ Set.Ioo (0:ℝ) 1) (hq : 0 ≤ q) (hl : r^3*q < 1)
    (hg : ContinuousOn G {x | x ≠ 0}) (hs : ∀ x ≠ 0, G (r • x) = T (G x))
    {m : ℕ} (hm : (T - q • 1)^m = 0) : IntegrableOn G (puncture 1) := by
  have hg₀ := shell_summable hr.1 hq hl hg hs (m := m) (fun x _ => by rw [hm]; rfl)
  have hi : IntegrableOn G (⋃ n, shell r n) :=
    integrableOn_iUnion_of_summable_integral_norm (shell_integrable hr.1 hg) hg₀
  refine hi.mono_set fun x hx => ?_
  have he : ∃ n : ℕ, r^n < ‖x‖ :=
    ((tendsto_pow_atTop_nhds_zero_of_lt_one hr.1.le hr.2).eventually (gt_mem_nhds hx.1)).exists
  have hn := Nat.find_spec he
  have h₀ : ∀ n : ℕ, r^n < ‖x‖ → Nat.find he ≤ n := fun _ h => Nat.find_min' he h
  generalize Nat.find he = n at hn h₀
  cases n with
  | zero => exact (hx.2.not_ge (by simpa using hn.le)).elim
  | succ n =>
    refine Set.mem_iUnion.mpr ⟨n,hn.le,le_of_not_gt (fun h => ?_)⟩
    exact Nat.not_succ_le_self _ (h₀ _ h)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Insertion
end
