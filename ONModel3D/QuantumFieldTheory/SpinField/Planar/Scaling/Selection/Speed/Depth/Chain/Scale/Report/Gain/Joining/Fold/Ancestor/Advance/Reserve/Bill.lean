module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Ancestor.Advance.Reserve.Forecast
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Ancestor.Advance.Reserve.Total
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! Apply the exact reverse walk to the shortened walk and the common small exponential factor. -/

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

local notation "s₀" => order k r 0
local notation "s₁" => 2*(2*s₀)
local notation "s₂" => 2*(2*s₁)

def charge (k t : ℕ) (B D δ : ℝ) :=
  bill k t (2*crossPrice (B*δ) B (B*D) (B*D*δ)) (4*B+1) B (B*D*δ) B (B*D*δ) B

theorem gap_order (k r : ℕ) : r ≤ 2*(2*order k r 0) := by
  have h : r ≤ order k r 0 := Nat.le_mul_of_pos_left _ (by positivity)
  omega

variable [Nonempty A]

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 4096 in
theorem settle (hr : 0 < r) (hB : 1 ≤ B) (hD : 0 < D) (hc' : 0 < c)
    (hn : n ≤ M) (hn' : 32 ≤ n) (ht : t ≤ n) (ht' : 0 < t) (hj : demand k s₁ ≤ J)
    (hw : ∀ i ≤ t, Weights (hq i) (H i) k J m M B)
    (hl : ∀ i < t, Leakage (hq i) (H i) k s₁ m M B c)
    {f : Word A n → Direction}
    (hf : BoundedJet (table (q 0) (hq 0) (box n)) k J D f)
    (hlocal : Exterior.Local k f)
    (h₀ : G 0 = crop hn (centeredTest (table (q 0) (hq 0) (box n))
      (Exterior.read (box (n/4))) (Marginal.weight (H 0) n) f))
    (hx : Nearby hq k s₁ t (B*initial B D) (B*initial B D*exp (-(c*t))) G)
    (hs : ∀ i < t, K.push (q i) = q (i+1))
    (hu : ∀ i < t, Sheet.Ready hc (hq i) (hq (i+1)) (H i) (H (i+1)) e₁ k s₀
      (B*exp (-(c*t))) B)
    (hg : ∀ i < t, BoundedJet (μ i) k s₂ (B*initial B D) (G i))
    (hnx : ∀ i < t, G (i+1) = nextTest hc (hq i) (H i) (G i))
    {v : Direction} (hv : BoundedJet (μ t) k s₂ (B*initial B D*exp (-(c*t)))
      (fun x => G t x - v))
    {z : ℕ → ℝ} (hpay : ∀ C, BoundedJet (μ t) k r C (G t) → |z t| ≤ B*C)
    (hd : ∀ i < t, |z (i+1)-z i| ≤ B*initial B D*exp (-(c*t))) :
    |z 0| ≤ charge k t (cost B) D (exp (-(c*t))) := by
  have ha := le_cost hB
  have hb := (zero_lt_one.trans_le hB).trans_le ha
  have h₁ := gap_order k r
  have h₂ : s₂ ≤ J := (le_max_left _ _).trans hj
  have h₃ : 2*(2*r) ≤ s₂ := by omega
  have h₄ := within hB hD.le
  have h₅ := mul_le_mul_of_nonneg_right h₄ (Real.exp_pos (-(c*t))).le
  have ha' := mul_le_mul_of_nonneg_right ha (Real.exp_pos (-(c*t))).le
  obtain ⟨hW,hI⟩ := (hw t le_rfl).pair hr (h₃.trans h₂) (le_combine M m) e₁
  exact walk hc hq (n := n/4) (H := H) (G := G) (A₀ := forecast hq H n G)
    hr (by positivity) hb (by positivity) (by positivity) (by positivity)
    (fun _ => rfl) hs (fun i hi => Sheet.Ready.mono _ _ _ (hu i hi) ha' ha)
    (fun i hi => (hg i hi).mono h₄) hnx (fun _ _ hi => forecast_pos hi)
    (exterior (hc := hc) (by omega) hB hD hc' hn hn' ht hw h₂ ((le_max_right ..).trans hj)
      hl hf hlocal h₀ hx) ht' (hW.mono ha) (hI.mono ha)
    ((Decay.lower hv le_rfl (by omega) h₃).mono h₅)
    (fun C h => (hpay C h).trans (mul_le_mul_of_nonneg_right ha h.1))
    (fun i hi => (hd i hi).trans h₅)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Advance.Reserve
end
