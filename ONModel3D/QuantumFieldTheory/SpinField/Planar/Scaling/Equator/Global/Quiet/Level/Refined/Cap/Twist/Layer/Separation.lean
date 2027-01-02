module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Layer.Buffer
import Mathlib.Tactic.Linarith

/-! Grid and geometric separation in the restricted chart.
Unused indices have a common anchor outside the closed unit disk. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Layer

open Set Metric
open UniqueCFT.Entropy.PulseWord.Algebra
open UniqueCFT.Modular.Inclusion (Ground)
open UniqueCFT.Entropy.Pulse (planeNet)

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {M : Set ℂ → VonNeumannAlgebra H} {Ω x : H}
    {P Q R B : VonNeumannAlgebra H} {I E O T V : Set ℂ}
    {c : ℂ} {s r i o : ℝ}

open Cell (InteriorExact ExteriorExact Resolves index algebra tile)
open UniqueCFT.Entropy.PulseWord.Algebra (join_le join_mono)

variable {A : Set ℂ} {ι : Type} [DecidableEq ι] [Fintype ι] {D : ι → Set ℂ}

open Cell (anchor anchor_mem grid grid_separates grid_far apart Fine)
open Refined.Parity (Far)
variable {a δ : ℝ} {L : Finset ι}

local notation "G" => tile V D
local notation "J" => index V D
local notation "Y" => anchor G

omit [Fintype ι] in
theorem size (h : V ⊆ ball 0 1) (D : ι → Set ℂ) (k : Finset ι) :
    ‖anchor (tile V D) k‖ ≤ 6 := by
  by_cases hk : (tile V D k).Nonempty
  · exact (mem_ball_zero_iff.mp (h (anchor_mem hk).1)).le.trans (by norm_num)
  rw [Cell.anchor_empty hk]
  norm_num

theorem outside_anchor (h : V ⊆ ball 0 1) (he : E ⊆ V) (d : Resolves V D E)
    (hl : L ∈ (J E)ᶜ) : Y L ∉ E := by
  by_cases ht : (G L).Nonempty
  · exact fun hz => d.miss (Finset.mem_compl.mp hl) (anchor_mem ht) (subset_closure hz)
  rw [Cell.anchor_empty ht]
  intro hz
  have hh := mem_ball_zero_iff.mp (h (he hz))
  norm_num at hh

theorem far (h : V ⊆ ball 0 1) (h₁ : E ⊆ V) (h₂ : O ⊆ V)
    (ha : 0 < a) (hf : Fine G (a/8))
    (i : Resolves V D I) (e : Resolves V D E) (o : Resolves V D O)
    (hi : Buffer I E δ) (ho : Buffer E O δ) (hd : 16*a < δ) :
    Far (apart G (3*(a/8))) (grid G a) (J I) (J E)ᶜ ∧
      Far (apart G (3*(a/8))) (grid G a) (J O)ᶜ (J E \ J I) := by
  constructor
  · intro j hj k hk
    have hg := hi _ (subset_closure (Cell.anchor_inside i hj)) _ (outside_anchor h h₁ e hk)
    have hw := grid_separates ha (size h D j) (size h D k) (hd.trans_le hg)
    exact ⟨grid_far ha (by linarith only [ha]) hf hw,hw⟩
  intro j hj k hk
  have hg := ho _ (subset_closure (Cell.anchor_inside e (Finset.mem_sdiff.mp hk).1))
    _ (outside_anchor h h₂ o hj)
  rw [dist_comm] at hg
  have hw := grid_separates ha (size h D j) (size h D k) (hd.trans_le hg)
  exact ⟨grid_far ha (by linarith only [ha]) hf hw,hw⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Layer
end
