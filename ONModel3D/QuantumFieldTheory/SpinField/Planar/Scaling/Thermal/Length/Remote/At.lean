module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Remote.Field
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak.Choose.Mono

/-! Entering the enlarged window leaves every clock in that
window untouched. The entrance is outside the cube with one
smaller enlargement factor. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Remote

open StatisticalMechanics.PhaseDiagram Critical
open Arrival (cube)
open Weak (erase ghost target)
open Weak.Choose (At)

variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I]
    {G : NonGaussian.Bridge.Graph I E} {S : Finset I} {p : I → Site}
    {q r : Option I → ℝ} {y : I} {j : Option I} {h : ℝ} {hh : 0 ≤ h}
    {s t L l N : ℕ} {w z : Site}

theorem entrance (ht : 1 ≤ t) (hl : l < L) (hs : L*t ≤ s) (hz : z ∈ box (2*s))
    (hstep : ∀ i j, G.jump i j ≠ 0 → p j ∈ box (3*s) → ‖p i - p j‖ = 1)
    (ha : At (ghost G S hh) q none (target p z (L*t)) (some y) r) :
    p y - z ∉ box (l*t) := by
  have hy : p y - z ∈ box (L*t) := ha.entered.inside
  have hy' : p y ∈ box (3*s) := by
    refine mem_box_norm.mpr ((norm_le_norm_sub_add (p y) z).trans
      ((add_le_add (mem_box_norm.mp hy) (mem_box_norm.mp hz)).trans ?_))
    exact_mod_cast (show L*t + 2*s ≤ 3*s by omega)
  obtain ⟨_|i,hb,hi,he⟩ := ha.step
  · exact (hb rfl).elim
  rw [Weak.ghost_jump] at he
  intro hm
  apply hi
  change p i - z ∈ box (L*t)
  have hu := norm_le_norm_sub_add (p i-z) (p y-z)
  rw [sub_sub_sub_cancel_right,hstep i y he hy'] at hu
  refine mem_box_norm.mpr (hu.trans ((add_le_add le_rfl (mem_box_norm.mp hm)).trans ?_))
  have hk := Nat.mul_le_mul_right t hl
  rw [Nat.succ_mul] at hk
  exact_mod_cast (show 1+l*t ≤ L*t by omega)

theorem at_clear {π : ↥(box N) → I}
    (hp : ∀ x, cube w (4*s) x → p (π x) = x.val - w)
    (hc : Linear.Clear ((q ∘ some) ∘ π) w (4*s))
    (hs : L*t ≤ s) (hz : z ∈ box (2*s))
    (ha : At (ghost G S hh) (erase*q) none (target p z (L*t)) j r) :
    Linear.Clear ((r ∘ some) ∘ π) (w+z) (L*t) := by
  have hu : ‖z‖ + (↑(L*t:ℕ):ℝ) ≤ ↑(4*s:ℕ) :=
    (add_le_add (mem_box_norm.mp hz) le_rfl).trans
      (by exact_mod_cast (show 2*s+L*t ≤ 4*s by omega))
  have hd (x : I) : r (some x) ≤ q (some x) := by
    have hh := ha.entered.decrease (some x)
    rwa [Pi.mul_apply,show erase (some x) = 1 from rfl,one_mul] at hh
  have hw := hc.shift hu
  refine ⟨fun x => ha.entered.nonnegative (some (π x)),
    fun x => (hd (π x)).trans (hc.upper x),hw.room,?_⟩
  intro x hx
  have hi : target p z (L*t) (some (π x)) := by
    change p (π x) - z ∈ box (L*t)
    rw [hp x (Linear.cube_shift hu hx),sub_sub]
    exact hx
  have he := ha.entered.intact _ hi
  rw [Pi.mul_apply,show erase (some (π x)) = 1 from rfl,one_mul] at he
  exact he.trans (hw.intact x hx)

theorem restore (hq : 0 ≤ q)
    (ha : At (ghost G S hh) (erase*q) none (target p z (L*t)) j r) :
    0 ≤ Source.table (r ∘ some) (q none) ∧ Source.table (r ∘ some) (q none) ≤ q ∧
      Source.table (r ∘ some) (q none) none = q none := by
  refine ⟨Source.table_nonneg (fun x => ha.entered.nonnegative (some x)) (hq none),?_,rfl⟩
  rintro (_|i)
  · exact le_rfl
  have hu := ha.entered.decrease (some i)
  rw [Pi.mul_apply,show erase (some i) = 1 from rfl,one_mul] at hu
  exact hu

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Remote
