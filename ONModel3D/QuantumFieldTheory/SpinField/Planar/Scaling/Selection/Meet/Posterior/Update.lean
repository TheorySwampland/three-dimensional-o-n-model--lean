module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Posterior.Coefficient
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Trajectory.Local
import Mathlib.Tactic.Linarith

/-! Pass from Taylor errors for the two true updates to the
common nonlinear equation. The highest mixed term has an extra
small factor from the next-layer reading. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Posterior

open Asymptotics Real Filter Finset
open scoped Topology

open Green Trajectory

variable {ι E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {l : Filter ι} {a : ι → ℝ}

theorem mixed {L : ι → FormalMultilinearSeries ℝ E (F →L[ℝ] F)}
    {v : ι → E} {d : ι → F} {k m : ℕ}
    (ha : PositiveScale l a) (hL : Controlled l a L)
    (hv : Input l a v) (hd : Input l a d) (hk : m ≤ k) :
    (fun s => term L (k+1) v s (d s)) =O[l] rate a (m+1/2) := by
  have ht := ((hv.power hL (k+1)).norm_left.mul hd.small.norm_left).congr_right
    (rate_mul a ((k+1:ℕ)-1/2) (9/10))
  refine (IsBigO.of_norm_le fun s => (term L (k+1) v s).le_opNorm (d s)).trans (ht.trans ?_)
  have hh : (m:ℝ) ≤ k := by exact_mod_cast hk
  apply rate_mono ha
  push_cast
  linarith only [hh]

theorem actual_power (ha : PositiveScale l a) (m : ℕ) :
    (fun s => a s ^ (m+1)) =O[l] rate a (m+1/2) := by
  have he : (fun s => a s ^ (m+1)) =O[l] rate a ((m+1:ℕ):ℝ) :=
    ((scale_rate ha).pow (m+1)).congr_right fun _ => by rw [rate_pow,one_mul]
  exact he.trans (rate_mono ha (by push_cast; linarith))

namespace Base

variable (b : Base ι E F) {v : ι → ℤ → E} {p : ι → ℤ → F}

/-- The second component subtracts the law from the *same* layer. -/
def state (v : ι → ℤ → E) (p : ι → ℤ → F) (s : ι) (i : ℤ) :=
  (v s i,p s i - b.law s i)

/-- Potential update and actual, uncentered posterior reading at a
common sufficiently high finite order. No estimate involving the
formal nonlinear response is needed here. -/
def Taylor (l : Filter ι) (a : ι → ℝ) (v : ι → ℤ → E) (p : ι → ℤ → F) : Prop :=
  ∀ i : Position l a, ∀ m : ℕ, ∃ k ≥ m,
    (fun s => v s (i.val s+1) - jet (fun t => b.forward t (i.val t)) k
      (fun t => v t (i.val t)) s) =O[l] (fun s => a s ^ m) ∧
    (fun s => p s (i.val s) - jet (fun t => b.posterior t (i.val t)) k
      (fun t => v t (i.val t)) s (p s (i.val s+1))) =O[l] fun s => a s ^ m

theorem state_input (hv : ∀ i : Position l a, Input l a (fun s => v s (i.val s)))
    (hp : ∀ i : Position l a, Input l a (fun s => p s (i.val s) - b.law s (i.val s)))
    (i : Position l a) : Input l a (fun s => b.state v p s (i.val s)) := by
  intro ε he
  refine IsBigO.trans ?_ ((hv i ε he).norm_left.add (hp i ε he).norm_left)
  apply IsBigO.of_norm_le
  intro s
  rw [state,Prod.norm_def]
  exact max_le (le_add_of_nonneg_right (norm_nonneg _))
    (le_add_of_nonneg_left (norm_nonneg _))

theorem actual (v : ι → ℤ → E) (p : ι → ℤ → F) (i : ι → ℤ) (k : ℕ) (s : ι) :
    action b.currentRow b.nextRow (b.state v p) s (i s) -
      jet (fun t => b.nonlinear t (i t)) (k+1)
        (fun t => (b.state v p t (i t),b.state v p t (i t+1))) s =
        (v s (i s+1) - jet (fun t => b.forward t (i t)) (k+1) (fun t => v t (i t)) s,
          p s (i s) - jet (fun t => b.posterior t (i t)) (k+1)
            (fun t => v t (i t)) s (p s (i s+1)) +
          term (fun t => b.posterior t (i t)) (k+1) (fun t => v t (i t)) s
            (p s (i s+1) - b.law s (i s+1))) := by
  have h := identity _ _ _ (b.centered s (i s)) (b.exact s (i s))
    (b.state v p s (i s)) (b.state v p s (i s+1)) k
  simp only [state,sub_add_cancel] at h
  exact h

theorem updates (ha : PositiveScale l a) (hL : Growth l b.posterior)
    (hv : ∀ i : Position l a, Input l a (fun s => v s (i.val s)))
    (hp : ∀ i : Position l a, Input l a (fun s => p s (i.val s) - b.law s (i.val s)))
    (ht : b.Taylor l a v p) :
    Updates l a b.currentRow b.nextRow (b.state v p) b.nonlinear := by
  intro i m
  obtain ⟨k,hk,h₁,h₂⟩ := ht i (m+1)
  cases k with
  | zero => omega
  | succ k =>
    obtain ⟨D,hD,hd⟩ := i.size
    have hm := mixed ha (hL.moving ha hD hd) (hv i) (hp (i.next ha)) (Nat.le_of_succ_le_succ hk)
    have he := actual_power ha m
    have h := (h₁.trans he).norm_left.add (((h₂.trans he).add hm).norm_left)
    refine ⟨k+1,(by omega),IsBigO.trans ?_ h⟩
    apply IsBigO.of_norm_le
    intro s
    rw [b.actual v p i.val k s,Prod.norm_def]
    exact max_le (le_add_of_nonneg_right (norm_nonneg _))
      (le_add_of_nonneg_left (norm_nonneg _))

end Base

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Posterior
