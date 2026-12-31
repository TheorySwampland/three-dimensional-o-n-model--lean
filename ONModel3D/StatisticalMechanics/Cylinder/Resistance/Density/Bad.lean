module

public import ONModel3D.StatisticalMechanics.Cylinder.Resistance.Density.Return
public import ONModel3D.StatisticalMechanics.Cylinder.Resistance.Density.Rate
public import ONModel3D.StatisticalMechanics.Cylinder.Resistance.Spread.Weight
import Mathlib.Tactic

/-! If all the selected diagonal values are small, either a block
estimate fails or a deterministic family of short paths has a small
squared-radius product. The same offset is used at all the starts. -/

@[expose] public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Resistance.Density

open Finset Typical
open Resistance.Spread (Family run net dest dest_mem)
open Cylinder.Sign (axis conduct)

variable {T : Type} [AddCommGroup T] [Fintype T] [DecidableEq T] {N : ℕ+}
    {p : Site →+ T} {β h c C W τ ε a : ℝ} {σ : T → Spin N}
    {s H k n : ℕ} {X : Finset Site} {b : Fin 3}

structure Block (β : ℝ) (p : Site →+ T) (h a W τ ε : ℝ) (n : ℕ) (j : T)
    (σ : T → Spin N) : Prop where
  anchor : a * (n:ℝ)^3 ≤ Sign.diagonal β p h n j σ
  field : Real.exp (-W*n) ≤ Sign.field β p h σ j
  gap : Sign.gap β p h τ n j j σ ≤ ε * (n:ℝ)^7

theorem bad (R : Rate β c C W) (hβ : 0 < β) (hh : 0 < h) (hu : h ≤ 1)
    (ha : 0 < a) (hk : 0 < k) (hf : Family H k b X)
    (hs : 0 < s) (hH : 20*H ≤ s) (hp : Set.InjOn p (box (7*s) : Set Site))
    (he : Real.exp (-(R.τ*(↑(R.d*s):ℝ))) ≤ a/8) (i : T)
    (hb : ∀ x ∈ X, Block β p h a W R.τ (R.loss a k) (R.d*s) (i+p x) σ)
    (hl : ∀ x ∈ X, conduct β p h σ (i+p x) (i+p x) < Real.exp (-(R.Z*s))) :
    ∃ v ∈ cube s, Sign.weight |axis σ| (net (fun u => i+p u) H b v X) <
      Real.exp (-(R.Z*s*k/32)) := by
  have hm (x) (hx : x ∈ X) := (hb x hx).field
  obtain ⟨v,hv,hv'⟩ := common hβ hh ha R.truncate hf hs hH
    (Nat.mul_le_mul_right _ R.length) (R.loss_le a hk s) he i
    (fun x hx => (Real.exp_pos _).trans_le (hm x hx))
    (fun x hx => (hb x hx).anchor) (fun x hx => (hb x hx).gap)
  have hp' : Set.InjOn (fun u => i+p u) (box (7*s) : Set Site) :=
    fun _ hx _ hy heq => hp hx hy (add_left_cancel heq)
  have hz := mul_pos (one_pos.trans_le R.positive) (Nat.cast_pos.mpr hs)
  refine ⟨v,hv,hf.thin hH hv hp' (abs_nonneg _) (axis_bound σ) hz hk ?_⟩
  intro x hx
  have hm' := hm x hx
  rw [neg_mul] at hm'
  exact lt_of_not_ge fun h => (hl x hx).not_ge
    (return_leg hβ hh hu R.denominator hz.le (R.change_le hβ hs) i b x
      (dest_mem b hH (hf.inside hx) hv) hm' (hv' x hx) h)

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Resistance.Density
