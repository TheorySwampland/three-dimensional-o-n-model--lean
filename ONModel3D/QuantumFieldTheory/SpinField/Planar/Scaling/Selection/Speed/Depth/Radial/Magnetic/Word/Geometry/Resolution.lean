module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Geometry.Range
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Geometry.Point
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The ambient lattice resolves all active legs far beyond the common
comparison depth. Both their positions and their individual units are
accurate relative to the nominal size of the corresponding leg. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Geometry

open Network Diagram Cut
open QFTInfra.Foundation (Point radius)
open Finset
open scoped Classical
open Critical Filter NonGaussian
open Equator.Rigid (axialUnit)
open scoped Topology
open Stress (position)

variable {s : Shape} {B : ℕ} {A T δ : ℝ} {R : Spacing} {x : Data s}

def Fine (R : Spacing) (T δ : ℝ) (B : ℕ) (x : Data s) :=
  ∀ i, (spacing T).val ≤ δ * (R.val * size B x (first i))

structure Accurate (R : Spacing) (T δ : ℝ) (B : ℕ) (x : Data s) (u : Atom s) : Prop where
  ambient : (spacing T).val ≤ δ * unit B x u
  upper : width R T B x u ≤ unit B x u
  error : unit B x u - width R T B x u ≤ δ * unit B x u
  point : radius (position (spacing T) (site R T B x u) - loc B x u) ≤ 8 * δ * unit B x u

theorem Fine.bound (h : Fine R T δ B x) (hf : Tree.Fits R T A B x)
    (hδ : 0 ≤ δ) (u : Atom s) :
    (spacing T).val ≤ δ * unit B x u := by
  have hh (i) := (h i).trans (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left
    (Diagram.positive (Nat.cast_pos.mpr hf.pos) x (first i)).le hf.small) hδ)
  rcases u with i | ⟨i,j,p,k⟩
  · exact hh (.inl i)
  refine (hh (.inr i)).trans (mul_le_mul_of_nonneg_left ?_ hδ)
  change scale B x i 0 ≤ scale B x i j
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (Nat.one_le_cast.mpr hf.pos)
    (Nat.zero_le j)) (x.2 i).2.property.le

theorem Fine.widths (h : Fine R T δ B x) (hf : Tree.Fits R T A B x)
    (hδ : 0 ≤ δ) (u : Atom s) :
    width R T B x u ≤ unit B x u ∧ unit B x u - width R T B x u ≤ δ * unit B x u := by
  rcases u with i | ⟨i,j,p,k⟩
  · rw [width_leg,unit,sub_self]
    exact ⟨le_rfl,mul_nonneg hδ (x.1 i).2.1.property.le⟩
  have hp : 0 ≤ (B:ℝ)^j := pow_nonneg (Nat.cast_nonneg _) _
  have h₁ := mul_le_mul_of_nonneg_left (Tree.entry_le hf.pos R T x (.inr i)) hp
  have h₂ := mul_le_mul_of_nonneg_left (Tree.le_entry R T B x (.inr i)).le hp
  have h₃ := mul_le_mul_of_nonneg_left (h (.inr i)) hp
  change _ ≤ (B:ℝ)^j * (R.val * ((x.2 i).2.val * (B:ℝ)^0)) at h₁
  change (B:ℝ)^j * (R.val * ((x.2 i).2.val * (B:ℝ)^0)) ≤ _ at h₂
  change _ ≤ (B:ℝ)^j * (δ * (R.val * ((x.2 i).2.val * (B:ℝ)^0))) at h₃
  simp only [pow_zero,mul_one] at h₁ h₂ h₃
  constructor
  · apply (mul_le_mul_iff_right₀ R.property).mp
    rw [width_mark hf,unit,scale]
    exact h₁.trans_eq (by ring)
  apply (mul_le_mul_iff_right₀ R.property).mp
  rw [mul_sub,width_mark hf,unit,scale]
  linarith only [h₂,h₃]

theorem Fine.accurate (h : Fine R T δ B x) (hf : Tree.Fits R T A B x)
    (hδ : 0 ≤ δ) (u : Atom s) (hu : Allowed u) : Accurate R T δ B x u := by
  obtain ⟨h₁,h₂⟩ := h.widths hf hδ u
  have ht := h.bound hf hδ u
  refine ⟨ht,h₁,h₂,?_⟩
  rcases u with i | ⟨i,j,p,k⟩
  · refine (cell (spacing T) (x.1 i).1).trans ?_
    linarith only [ht,show 0 < (spacing T).val from (spacing T).property]
  have hn := sub_nonneg.mpr h₁
  have he := mul_le_mul_of_nonneg_left (show radius p ≤ 4 from hu.2) hn
  refine (shifted (spacing T) (Cut.Lattice.atMark R T B x i j) (x.2 i).1 p
    (r := scale B x i j) h₁).trans ?_
  change 4*(spacing T).val +
    (unit B x (.inr (i,j,p,k)) - width R T B x (.inr (i,j,p,k))) * radius p ≤ _
  linarith only [h₂,ht,he]

variable {l : Filter ℕ} {s₀ ℓ : ℝ} {w J : ℕ → ℝ}

theorem resolution (hw : Meet.PositiveScale l w) (hc : Common l w J) (hl : l ≤ atTop)
    (hℓ : 0 < ℓ) (s₀ : ℝ) (R : Spacing) (B : ℕ) (L M : ℝ) :
    ∀ᶠ n in l, ∀ {s : Shape} (x : Data s), Tree.Within B (L * Meet.Weight.actual w J n) x →
      Fine R (time s₀ ℓ n) (Real.exp (-M * Meet.Weight.actual w J n)) B x := by
  have ht := ((Real.tendsto_exp_atTop.comp (Word.Wall.depth_time hw hc hl s₀ hℓ (L+M))).const_mul_atTop
    R.property).eventually_ge_atTop 1
  filter_upwards [ht] with n hn s x hx i
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (hx i).1 R.property.le) (Real.exp_pos _).le)
  let t := time s₀ ℓ n
  let m : ℝ := Meet.Weight.actual w J n
  change Real.exp (-t) ≤ Real.exp (-M*m) * (R.val * Real.exp (-(L*m)))
  rw [Real.exp_neg,inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
  change 1 ≤ R.val * Real.exp (t-(L+M)*m) at hn
  refine hn.trans_eq ?_
  rw [show t-(L+M)*m = -M*m + (-(L*m)) + t by ring,Real.exp_add,Real.exp_add]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Geometry
end
