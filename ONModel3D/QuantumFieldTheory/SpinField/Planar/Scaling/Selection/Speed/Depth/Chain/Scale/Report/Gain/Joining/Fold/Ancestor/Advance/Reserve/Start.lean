module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Ancestor.Advance.Reserve.Segment
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! Build the reverse sequence from the cropped centered test and read its first coefficient. -/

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

variable [Nonempty A] {Z : ℕ → (Word A M → Direction) → ℝ}

local notation "μ" => fun i => table (q i) (hq i) (box M)
local notation "s₀" => order k r 0
local notation "s₁" => 2*(2*s₀)
local notation "s₂" => 2*(2*s₁)

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 4096 in
theorem Segment.start {hn : n ≤ M} (h : Segment hc hq H k r J t n hn B c Z)
    (hr : 0 < r) (hJ : 0 < J) (hB : 1 ≤ B) (hc' : 0 < c)
    (hn' : 32 ≤ n) (ht : t ≤ n) (ht' : 0 < t) (hD : 0 < D)
    {g : Word A (n/2) → Direction}
    (hg : BoundedJet (table (q 0) (hq 0) (box (n/2))) k (weightOrder k r J) D g) :
    |Z 0 (crop hn (centeredTest (table (q 0) (hq 0) (box n)) (Exterior.read (box (n/4)))
      (Marginal.weight (H 0) n) (g ∘ extract (Nat.div_le_self n 2))))| ≤
    charge k t (cost B) D (exp (-(c*t))) := by
  obtain ⟨hs,hw,hl,hu,hpay,he⟩ := h
  let f := crop (Nat.div_le_self n 2) g
  let g₀ := centeredTest (table (q 0) (hq 0) (box n)) (Exterior.read (box (n/4)))
    (Marginal.weight (H 0) n) f
  let G : ℕ → Word A M → Direction :=
    Nat.rec (motive := fun _ => Word A M → Direction) (crop hn g₀)
      (fun i v => nextTest hc (hq i) (H i) v)
  have hnxt : ∀ i < t, G (i+1) = nextTest hc (hq i) (H i) (G i) := fun _ _ => rfl
  have hf := crop_bound (hq 0) (by have := weight_two k r hJ; omega)
    (Nat.div_le_self n 2) hg
  have hf' := crop_local (Nat.div_le_self n 2) le_rfl k g
  have h₀ : BoundedJet (μ 0) k J (initial B D) (G 0) :=
    centered hB hD.le hJ hn (hw 0 (Nat.zero_le _)) (le_max_left ..) hf
  obtain ⟨htime,⟨v,hv⟩,hx,hd⟩ := he G g₀ (initial B D) (initial_pos hB hD) rfl h₀ hnxt
  exact settle (hc := hc) (G := G) (z := fun i => Z i (G i)) (v := v)
    hr hB hD hc' hn hn' ht ht' (le_max_right ..) hw hl hf hf' rfl hx hs hu htime hnxt hv
    (hpay (G t)) hd

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Advance.Reserve
end
