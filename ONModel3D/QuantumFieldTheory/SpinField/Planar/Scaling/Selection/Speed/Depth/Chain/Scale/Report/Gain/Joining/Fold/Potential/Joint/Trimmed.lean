module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Joint.Whole
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Joint.Narrow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Pay the two spatial tails and return to the fine and coarse tests on their original boxes. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Insert

open Finset PowerSeries WordJet WordJet.Refine WordJet.Shield
open scoped Classical
open UniqueCFT.Report (Law)
open Reference
open Meet.Taylor (table)
open Meet.Terminal (support)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Recovery.Layer.Band.Tree (combine le_combine)
open Update.Ring (combine_mono)
open Recovery.Letter (Word)
open Reverse (Test lift)
open Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential
open Posterior (channel tableAt background crop)

variable {A : Type} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {m n M N j k t r a s : ℕ} {K : Channel (width m) A}
    {p q : Letters A} (hc : Meet.Mixing.Interior K)
    (hp : ∀ S x, 0 < entries p S x) (hq : ∀ S x, 0 < entries q S x)
    {E B D C ε : ℝ} {y : ℕ → Update.Power.Pair A s} {H : ℕ → Update.Layers A}
    {F T : ℕ → Reverse.Row A s}

theorem inner_fee (hc : 32 ≤ C) (he : 0 ≤ E) (hε : ((k:ℝ)+1)*ε ≤ E) :
    2*(C*(((k:ℝ)+1)*ε)*C) + C^15*E + 2*(C*(((k:ℝ)+1)*ε)*C) ≤ C^16*E := by
  have hC : 1 ≤ C := by linarith
  have h₀ : 0 ≤ C := zero_le_one.trans hC
  have h₁ : 2*(C*(((k:ℝ)+1)*ε)*C) ≤ 2*(C^15*E) := by
    rw [mul_right_comm C (((k:ℝ)+1)*ε),← sq]
    exact mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_left hε (sq_nonneg C)).trans
        (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hC (by decide : 2 ≤ 15)) he))
      (by norm_num)
  refine (add_le_add (add_le_add h₁ le_rfl) h₁).trans ?_
  rw [show C^16*E = C^15*E*C by ring]
  nlinarith only [mul_nonneg (mul_nonneg (pow_nonneg h₀ 15) he)
    (by linarith : 0 ≤ C-5)]

local notation "μ" => tableAt (m := m) hp N
local notation "ν" => table q hq (box N)
local notation "K₀" => channel hc N
local notation "K₁" => channel hc n
local notation "read₀" => Advance.weighted (Update.average hp s) F
local notation "read₁" => Advance.weighted (Update.average hq s) T

variable {hn : combine n m ≤ N} {hM : M ≤ N}
    {hN : combine N m ≤ s}
    {g : Word A (combine n m) → Direction} {G : Word A (combine N m) → Direction}
    {z : Word A n → Direction} {Z : Word A N → Direction}

set_option maxHeartbeats 1400000 in
theorem trimmed (ht : K.push p = q) (hr : 0 < r) (ht' : 0 < t)
    (ha : 2*(2*(2*(2*r))) ≤ a) (hb : ((k:ℝ)+1)*B ≤ C) (hj : n ≤ j)
    (hb' : 1 ≤ B) (hc' : 32 ≤ C) (he : 0 ≤ E) (he' : E ≤ 1)
    (hε : ((k:ℝ)+1)*ε ≤ E)
    (h : Testing hc hp hq y H (rows hp F hN) (rows hq T ((le_combine N m).trans hN))
      hn hM j k t r a B D C E)
    {f : Test A n} (hf : ∀ x, |f x| ≤ 1) (hg : Posterior.Envelope p k a B g)
    (hG : Posterior.Envelope p k (2*(2*r)) ε
      (G - crop (combine_mono m ((le_combine n m).trans hn)) g))
    (w : Direction) (hw : Posterior.Envelope q k r ε
      (fun x => reverseStep μ K₀ (background y m N) G x - (Z x + w)))
    (hz : Posterior.Envelope q k r ε (Z - crop ((le_combine n m).trans hn) z)) :
    let h₀ := hn.trans ((le_combine N m).trans hN)
    testNorm k 1 (pair (fun u => read₀ (crop h₀ u)) (fun x => (K₁ x).mean f) g -
      pair (fun u => read₁ (crop ((le_combine n m).trans h₀) u)) f z) ≤ C^16*E := by
  intro h₀
  let l := (le_combine n m).trans hn
  have h₁ := whole hc hp hq ht hr ht' ha hb hj hb' hc' he he' hε h hf hg hG w hw
  dsimp only at h₁
  rw [lift_mean hc l f] at h₁
  have h₂ := narrow hp hN (combine_mono m l) hr h.2.2.2.1
    (f := fun x => (K₁ x).mean f) (fun x => (K₁ x).abs_mean_bound hf)
    (hG.mono le_rfl (by omega : r ≤ 2*(2*r)) le_rfl)
  have h₃ := narrow hq ((le_combine N m).trans hN) l hr h.2.2.2.2.1 hf hz
  rw [← neg_sub,map_neg_eq_map] at h₂
  exact (triangle k (triangle k h₂ h₁) h₃).trans (inner_fee hc' he hε)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Insert
end
