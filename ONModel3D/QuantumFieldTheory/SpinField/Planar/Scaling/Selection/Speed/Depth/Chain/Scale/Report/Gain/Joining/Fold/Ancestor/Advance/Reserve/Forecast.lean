module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Ancestor.Advance.Reserve.Local
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Ancestor.Advance.Walk
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! Start the forecast at zero and use the actual conditional prediction at each positive time. -/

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
    {m M n k r J t : ℕ} {K : Channel (width m) A} {hc : Meet.Mixing.Interior K}
    {q : ℕ → Letters A} {hq : ∀ i S x, 0 < entries (q i) S x}
    {H : ℕ → ℕ → Layers A} {B D c δ : ℝ}
    {G : ℕ → Word A M → Direction}

local notation "π₀" => extract (le_combine M m)
local notation "π₁" => (extract (le_combine M m) ∘ Prod.fst (β := Word A M))
local notation "P₀" => fun i => Sheet.law hc (hq i) M
local notation "μ" => fun i => table (q i) (hq i) (box M)
local notation "W₀" => fun i => Marginal.weight (H i) (combine M m)
local notation "W₁" => fun i => Marginal.weight (H i) M
local notation "e₀" => (Exterior.read (box (n/4)) : Word A (combine M m) → _)
local notation "e₁" => (Exterior.read (box (n/4)) : Word A M → _)

def forecast (hq : ∀ i S x, 0 < entries (q i) S x)
    (H : ℕ → ℕ → Layers A) (n : ℕ) (G : ℕ → Word A M → Direction) (i : ℕ) :=
  if i = 0 then 0 else
    conditional (table (q i) (hq i) (box M)).mass (Exterior.read (box (n/4)))
      (Marginal.weight (H i) M) (G i)

def Nearby (hq : ∀ i S x, 0 < entries (q i) S x) (k r t : ℕ) (U V : ℝ)
    (G : ℕ → Word A M → Direction) : Prop :=
  ∀ i ≤ t, ∃ g : Word A (M/2) → Direction,
    BoundedJet (table (q i) (hq i) (box (M/2))) k (2*demand k r) U g ∧
    BoundedJet (table (q i) (hq i) (box M)) k (demand k r) V (G i - crop (Nat.div_le_self M 2) g)

theorem forecast_pos {i : ℕ} (hi : 0 < i) :
    forecast hq H n G i = conditional (μ i).mass e₁ (W₁ i) (G i) :=
  ite_eq_right hi.ne'

set_option maxHeartbeats 900000 in
theorem exterior (hr : 0 < r) (hB : 1 ≤ B) (hD : 0 < D) (hc' : 0 < c)
    (hn : n ≤ M) (hn' : 32 ≤ n) (ht : t ≤ n)
    (hw : ∀ i ≤ t, Weights (hq i) (H i) k J m M B)
    (hj : 2*(2*r) ≤ J) (he : Exterior.input k r ≤ J)
    (hl : ∀ i < t, Leakage (hq i) (H i) k r m M B c)
    {f : Word A n → Direction}
    (hf : BoundedJet (table (q 0) (hq 0) (box n)) k J D f)
    (hlocal : Exterior.Local k f)
    (h₀ : G 0 = crop hn (centeredTest (table (q 0) (hq 0) (box n))
      (Exterior.read (box (n/4))) (Marginal.weight (H 0) n) f))
    (hx : Nearby hq k r t (B*initial B D) (B*initial B D*exp (-(c*t))) G)
    (i : ℕ) (hi : i < t) :
    BoundedJet (P₀ i) k r (cost B*D*exp (-(c*t))) (fun x =>
      conditional (P₀ i).mass (e₀ ∘ Prod.fst) (W₀ i ∘ Prod.fst) (G i ∘ π₁) x -
        forecast hq H n G i (π₀ x.1)) := by
  by_cases h : i = 0
  · subst i
    rw [h₀]
    exact first hc hr hB hD hn hn' (hl 0 hi) (zero_le_one.trans hB) le_rfl
      (loss_le hc' le_rfl ht) hf he hlocal
  rw [forecast_pos (Nat.pos_of_ne_zero h)]
  obtain ⟨g,hg,hf'⟩ := hx i hi.le
  exact later hc hr hB hD (Real.exp_pos _).le hn hn' (hl i hi) le_rfl
    (loss_le hc' le_rfl (ht.trans hn)) (hw i hi.le) hj hg hf'

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Advance.Reserve
end
