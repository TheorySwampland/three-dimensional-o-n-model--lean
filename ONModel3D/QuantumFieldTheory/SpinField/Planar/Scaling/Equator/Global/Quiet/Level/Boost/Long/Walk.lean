module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Boost.Long.Chain
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Boost.Long.Size
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Start at the lower half-plane and advance the right edge one
pitch at a time. The number of steps is linear in the aspect ratio. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Boost.Long

open Set Real Loop.Time Biarc
open Strong.Opening (frameCharge)
open Refined.Cell (Seam)
open UniqueCFT.Modular.Inclusion (Ground)
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Entropy.PulseWord.Algebra
open scoped ENNReal

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {ξ : ℝ → H} {x : H} {τ : ℕ → ℝ} {V : Filter Light.Index}
    {c a s w p m r u : ℝ} {i : ℕ}

local notation "𝓜" => planeNet G.net

def position (l p : ℝ) (i : ℕ) := l+10^7*p+(i:ℝ)*p

def stage (l p w m : ℝ) : ℕ → Set ℂ
  | 0 => {z | z.im < 0}
  | i+1 => profile l (position l p i) w m

def count (l t p : ℝ) := ⌈(t-(l+10^7*p))/p⌉₊

theorem position_next (l p : ℝ) (i : ℕ) : position l p (i+1) = position l p i+p := by
  simp only [position,Nat.cast_add,Nat.cast_one]
  ring

theorem stage_open (l p w m : ℝ) (i : ℕ) : IsOpen (stage l p w m i) := by
  cases i with
  | zero => exact isOpen_lt Complex.continuous_im continuous_const
  | succ i => exact profile_open _ _ _ _

theorem stage_rim (h : Seamless 𝓜) (hr : Corner.Rotations G ξ)
    (l p w m : ℝ) (i : ℕ) : Seam 𝓜 (frontier (stage l p w m i)) := by
  cases i with
  | zero =>
    exact (line_im h hr 0).mono h (frontier_lt_subset_eq Complex.continuous_im continuous_const)
      isClosed_frontier
  | succ i => exact profile_rim h hr _ _ _ _

theorem lower (l p w m : ℝ) (i : ℕ) : stage l p w m 0 ⊆ stage l p w m i := by
  cases i with
  | zero => exact Subset.rfl
  | succ i => exact fun z hz => mem_below.mpr (.inl ((stereo_sign z).mpr hz))

namespace Size

variable (h : Size c a s w p m)
include h

theorem end_position : stop c a s ≤ position (start c a s) p (count (start c a s) (stop c a s) p) := by
  unfold position count
  have hp := h.small
  linarith only [(div_le_iff₀ hp).mp (Nat.le_ceil ((stop c a s-(start c a s+10^7*p))/p))]

theorem middle (hi : i < count (start c a s) (stop c a s) p) :
    position (start c a s) p i ∈ Ico (start c a s+10^7*p) (stop c a s) := by
  have hp := h.small
  have hh := Nat.lt_ceil.mp hi
  change (i:ℝ) < (stop c a s-(start c a s+10^7*p))/p at hh
  unfold position
  exact ⟨le_add_of_nonneg_right (by positivity),by linarith only [(lt_div_iff₀ hp).mp hh]⟩

theorem steps : (count (start c a s) (stop c a s) p:ℝ)+1 ≤ 10^18*(1+a/s) := by
  have hp := h.small
  have hs := h.depth.1
  have hi : 0 ≤ stop c a s-(start c a s+10^7*p) := by
    linarith only [h.length.1,h.pitch,hp]
  have hj := Nat.ceil_lt_add_one (div_nonneg hi hp.le)
  have hk := mul_lt_mul_of_pos_right hj hp
  rw [add_mul,div_mul_cancel₀ _ hp.ne'] at hk
  apply le_of_mul_le_mul_right _ hs
  rw [mul_assoc,add_mul (1:ℝ) (a/s) s,div_mul_cancel₀ _ hs.ne']
  unfold count
  have hh := congrArg (fun z : ℝ => (⌈(stop c a s-(start c a s+10^7*p))/p⌉₊:ℝ)*z) h.pitch
  linarith only [hk,hh,h.length.2,h.pitch,h.span.1,hp]

theorem grow (i : ℕ) : stage (start c a s) p w m i ∩ room c a s ⊆
    stage (start c a s) p w m (i+1) := by
  cases i with
  | zero => exact inter_subset_left.trans (lower _ _ _ _ _)
  | succ i =>
    intro z hz
    rw [stage,position_next]
    exact extends_right (by linarith only [(h.window hz.2).2.2] : 0 < stereo z 1)
      h.small h.rising hz.1

theorem walk [TopologicalSpace.SeparableSpace H] (q : Lower.Source G τ V)
    (v : Vacuum x) (hr : Corner.Rotations G ξ) (hc : Corner.Circles G)
    (hu : 0 ≤ u)
    (seed : Increment x 𝓜 (room c a s) {z | z.im < 0}
      (profile (start c a s) (start c a s+10^7*p) w m) (ENNReal.ofReal u))
    (move : ∀ r ∈ Ico (start c a s+10^7*p) (stop c a s),
      Increment x 𝓜 (room c a s) (profile (start c a s) r w m)
        (profile (start c a s) (r+p) w m) (ENNReal.ofReal u)) :
    fee x 𝓜 c a s w ≤ ENNReal.ofReal (10^18*(1+a/s)*u) := by
  let n := count (start c a s) (stop c a s) p
  refine (chain (n := n+1) (D := stage (start c a s) p w m) (u := ENNReal.ofReal u)
    q v hr hc h.span.1 h.depth.1 (stage_open _ _ _ _)
    (stage_rim ⟨q.planar,q.circles⟩ hr _ _ _ _) (fun i _ => h.grow i)
    rfl (inter_subset_left.trans (lower _ _ _ _ _)) (fun _ hz => h.covered h.end_position hz)
    ?_).trans ?_
  swap
  · rw [← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    rw [Nat.cast_add,Nat.cast_one]
    exact mul_le_mul_of_nonneg_right h.steps hu
  intro i hi
  cases i with
  | zero => simpa only [stage,position,Nat.cast_zero,zero_mul,add_zero] using seed
  | succ i =>
    rw [stage,stage,position_next]
    exact move _ (h.middle (Nat.lt_of_succ_lt_succ hi))

end Size

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Boost.Long
end
