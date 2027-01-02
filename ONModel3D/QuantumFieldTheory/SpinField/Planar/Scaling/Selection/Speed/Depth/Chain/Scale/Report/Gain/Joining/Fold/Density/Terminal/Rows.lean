module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Terminal.Read
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A common bound for both terminal rows only loses the length of the segment from its midpoint, including the term of index zero. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Terminal

open Filter Finset Reference MeasureTheory NonGaussian
open Actual
open Actual.Jet (Fields Laws Solvers)
open Recovery.Letter (Word)
open Recovery.Letter.Restart.Symmetry (Group3)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Meet.Reading (positive)
open Meet.Green (discount discount_pos discount_one)
open Fold.Potential.Posterior (crop)
open Word.Arm (Sampling)
open WordJet (Direction)
open PowerSeries (coeff)
open Real (exp)
open Actual.Ancestor.Advance (panel_read weighted weighted_terms read_envelope)
open Backward (signed signed_terms signed_read)
open Reverse (Cost normAt)
open scoped Classical

variable {A X : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {N m n k H i s t j r a : ℕ}
    {K : Channel (width m) A} {κ r₀ : ℝ}
    {β : Group3 →* Equiv.Perm A} {hc : Meet.Mixing.Interior K} {hκ : 0 < κ}
    {q : ℕ → ℕ → Letters A} {hq : ∀ s i, Lower (q s i) κ} {hh : ∀ s i, Homogeneous (q s i)}
    {l : Filter ℕ} {R S : ℕ → ℕ} {hs : ∀ s, N ≤ S s}
    {Y W : Fields X q} {F T : Laws A X S} {w : Solvers q S X} {ξ : X}
    {x : X} {B D E : ℝ}
open Fold.Potential.Posterior (Envelope)
variable [Nonempty A] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {D₀ : Detector A X} {hN : D₀.sites ⊆ box N} {u : ∀ n, Sampling X (n+1)}
    (b : Jet.Series l R β hc hκ hq hh D₀ hN hs u w r₀ Y F)
    (h : Fold.Potential.Column l R β hc hκ hq hh D₀ hN hs ξ Y F W T)
    (hR : ∀ᶠ s in l, 0 < R s)
local notation "p₀" => q s (R s+t)
local notation "p₁" => positive (hq s (R s+t)) hκ
local notation "W₀" => panel_read hκ hq F s x (R s+t)
local notation "S₀" => signed_read T s x (R s+t)

include b h hR in
theorem rows (k : ℕ) :
    ∃ r a : ℕ, 2 ≤ r ∧ ∀ γ > (0:ℝ), ∃ C ≥ (1:ℝ), ∀ᶠ s in l,
      ∀ x, ‖x‖ ≤ 1 → ∀ t ≤ R s, ∀ j ≤ k,
        Cost (q s (R s+t)) r a (C*exp (γ*t)) (F s x j (R s+t)) ∧
        Cost (q s (R s+t)) r a (C*exp (γ*t)) (T s x j (R s+t)) := by
  obtain ⟨r,a,hr,hc'⟩ := Backward.costs b h (k+1)
  refine ⟨r,a,hr,fun γ hγ => ?_⟩
  obtain ⟨C,hC,h₀⟩ := hc' γ hγ
  refine ⟨C*exp γ,one_le_mul_of_one_le_of_one_le hC (Real.one_le_exp_iff.mpr hγ.le),?_⟩
  filter_upwards [hR,h₀] with s hR h₀ x hx t ht j hj
  have hi : R s+t-1 < 2*R s := by omega
  obtain ⟨hf,hw⟩ := h₀ x hx _ hi j (Nat.lt_succ_of_le hj)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ R s+t)] at hf hw
  have hδ : C * discount γ (((R s+t-1 : ℕ):ℤ)-R s) ≤ C*exp γ*exp (γ*t) := by
    have h₁ : (((R s+t-1 : ℕ):ℤ)-R s).natAbs ≤ 1+t := by omega
    rw [discount,mul_assoc,← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (zero_le_one.trans hC)
    have h₂ := mul_le_mul_of_nonneg_left (Nat.cast_le (α := ℝ) |>.mpr h₁) hγ.le
    simpa only [Nat.cast_add,Nat.cast_one,mul_add,mul_one] using h₂
  have h₁ := mul_nonneg (zero_le_one.trans hC) (discount_pos γ (((R s+t-1 : ℕ):ℤ)-R s)).le
  exact ⟨hf.mono h₁ le_rfl le_rfl hδ,hw.mono h₁ le_rfl le_rfl hδ⟩

omit [Nonempty A] [NormedAddCommGroup X] [NormedSpace ℝ X] in
theorem both (hκ : 0 < κ) (hq : ∀ s i, Lower (q s i) κ)
    (hr : 0 < r) (hB : 1 ≤ B)
    (hu : ∀ j ≤ k, Cost (q s i) r a B (F s x j i) ∧ Cost (q s i) r a B (T s x j i))
    (hn : n ≤ S s) {g : Word A n → Direction} (hD : 0 < D)
    (hg : Fold.Potential.Posterior.Envelope (q s i) k r D g) (j : ℕ) (hj : j ≤ k) :
    |coeff j (panel_read hκ hq F s x i hn g)| ≤ ((k:ℝ)+1)*(B*(1+n)^a*D) ∧
    |coeff j (signed_read T s x i hn g)| ≤ ((k:ℝ)+1)*(B*(1+n)^a*D) := by
  have h₀ := zero_le_one.trans hB
  have hl := mul_le_mul_of_nonneg_right (add_le_add (Nat.cast_le (α := ℝ) |>.mpr hj)
    (le_refl 1)) (show 0 ≤ B*(1+n)^a*D by positivity)
  have h' := hg.mono hj le_rfl le_rfl
  exact ⟨(read_envelope (positive (hq s i) hκ) hr hB (F := fun d => F s x d i)
      (fun d hd => (hu d (hd.le.trans hj)).1) hn h').trans hl,
    (signed_envelope h₀ (U := fun d => T s x d i)
      (fun d hd => (hu d (hd.trans hj)).2) hn h').trans hl⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Terminal
end
