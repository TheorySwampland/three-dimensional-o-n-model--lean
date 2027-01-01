module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Ancestor.Advance.Reserve.Moment
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! Charge the exterior loss at the initial small box and at each later localized test. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Advance.Reserve

open Finset PowerSeries WordJet WordJet.Refine WordJet.Shield
open Reference
open Recovery.Letter (Word)
open Recovery.Layer.Band.Tree (combine le_combine extract)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Meet.Taylor (table)
open Marginal
open Update (Layers)
open Real (exp)
open Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential.Posterior (crop)
open scoped Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {p : Letters A} {m M n k r J t : ℕ} {H : ℕ → Layers A} {C B D c δ : ℝ}
    {hp : ∀ S x, 0 < entries p S x}

variable {K : Channel (width m) A} (hc : Meet.Mixing.Interior K)

local notation "π₀" => extract (le_combine M m)
local notation "π₁" => (extract (le_combine M m) ∘ Prod.fst (β := Word A M))
local notation "Ω" => Sheet.law hc hp M
local notation "μ" => table p hp (box M)
local notation "W₀" => Marginal.weight H (combine M m)
local notation "W₁" => Marginal.weight H M
local notation "e₀" => (Exterior.read (box (n/4)) : Word A (combine M m) → _)
local notation "e₁" => (Exterior.read (box (n/4)) : Word A M → _)

theorem first (hr : 0 < r) (hB : 1 ≤ B) (hD : 0 < D) (hn : n ≤ M) (hn' : 32 ≤ n)
    (h : Leakage hp H k r m M C c) (hC : 0 ≤ C) (hCB : C ≤ B)
    (he : exp (-(c*n)) ≤ δ)
    {f : Word A n → Direction} (hf : BoundedJet (table p hp (box n)) k J D f)
    (hj : Exterior.input k r ≤ J) (hl : Exterior.Local k f) :
    let f₀ := crop hn (centeredTest (table p hp (box n)) (Exterior.read (box (n/4)))
      (Marginal.weight H n) f)
    BoundedJet Ω k r (cost B*D*δ) (fun x =>
      conditional (Ω).mass (e₀ ∘ Prod.fst) (W₀ ∘ Prod.fst) (f₀ ∘ π₁) x - 0) := by
  have hu := h (U := box (n/4)) (by exact Subset.rfl) hn' (hn.trans (le_combine M m))
    hD (Decay.lower hf le_rfl (input_pos k hr) hj) hl
  exact (gap_zero hc hp hr hn hu).mono (mul_le_mul
    (mul_le_mul_of_nonneg_right (hCB.trans (le_cost hB)) hD.le)
    he (Real.exp_pos _).le (mul_nonneg (hC.trans (hCB.trans (le_cost hB))) hD.le))

theorem later (hr : 0 < r) (hB : 1 ≤ B) (hD : 0 < D) (hδ : 0 ≤ δ)
    (hn : n ≤ M) (hn' : 32 ≤ n)
    (h : Leakage hp H k r m M C c) (hCB : C ≤ B)
    (he : exp (-(c*M)) ≤ δ) (hw : Weights hp H k J m M B) (hj : 2*(2*r) ≤ J)
    {f : Word A M → Direction} {g : Word A (M/2) → Direction}
    (hg : BoundedJet (table p hp (box (M/2))) k (2*demand k r) (B*initial B D) g)
    (hf : BoundedJet μ k (demand k r) (B*initial B D*δ) (f - crop (Nat.div_le_self M 2) g)) :
    BoundedJet Ω k r (cost B*D*δ) (fun x =>
      conditional (Ω).mass (e₀ ∘ Prod.fst) (W₀ ∘ Prod.fst) (f ∘ π₁) x -
        conditional (μ).mass e₁ W₁ f (π₀ x.1)) := by
  have ha := zero_lt_one.trans_le hB
  have h₀ := mul_pos ha (initial_pos hB hD)
  have hg' := crop_bound hp (input_pos k hr) (Nat.div_le_self M 2)
    (Decay.lower hg le_rfl (input_pos k hr)
      ((le_max_right _ _ : Exterior.input k r ≤ demand k r).trans (show demand k r ≤ 2*demand k r by omega)))
  have ht := h (Critical.Cut.box_subset (Nat.div_le_div_right hn))
    (hn'.trans hn) (le_combine M m) h₀ hg' (crop_local _ le_rfl _ _)
  obtain ⟨hw₀,hi₀⟩ := hw.pair hr hj le_rfl e₀
  obtain ⟨hw₁,hi₁⟩ := hw.pair hr hj (le_combine M m) e₁
  have hl := ht.mono (mul_le_mul (mul_le_mul_of_nonneg_right hCB h₀.le)
    he (Real.exp_pos _).le (mul_nonneg ha.le h₀.le))
  exact (gap_near hc hp hr hw₀ hi₀ hw₁ hi₁
    (Decay.lower hf le_rfl (by omega) (le_max_left ..)) hl).mono (change_le hB hD.le hδ)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Advance.Reserve
end
