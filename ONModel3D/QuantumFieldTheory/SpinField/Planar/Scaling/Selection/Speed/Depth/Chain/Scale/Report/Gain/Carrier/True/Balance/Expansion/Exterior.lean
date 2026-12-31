module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Expansion.Gauge
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Restart.Layer.Mean

/-! Summing the clipped local representative over a grouped cube
leaves a single exterior word and a small error. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Balance

open Finset MeasureTheory Reference UniqueCFT.Report
open Recovery.Letter (Word)
open Recovery.Layer.Band.Tree (combine group)
open Meet.Reading (Hilbert)
open Meet.Taylor (table logChange loss)
open Meet.Restart.Layer (translate)
open Feedback (summed)
open Real (exp)
open Critical.Cut (box_subset)
open scoped Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {P : Precision} {p q : Letters A} {hp : ∀ S x, 0 < entries p S x}
    {hq : ∀ S x, 0 < entries q S x} {hh : Homogeneous q}
    {m s n a N I k i j : ℕ} {c d D b M κ : ℝ}
    {f g H : ∀ r, Word A r → ℝ}

theorem Gauge.outside {F : Word A s → ℝ} (h : Gauge P hh k i F)
    (hq : ∀ S x, 0 < entries q S x) (hk : 1 ≤ k) (hw : Within P a)
    (ha : n+s+1 ≤ a) (hN : a+s+1 ≤ N) :
    ∃ J : Word A N → ℝ, Outside n J ∧
      Moment (table q hq (box N)) k (P.err (i+1)) (fun x => bulk a F x - J x) := by
  obtain ⟨z,B,hB⟩ := h.localize
  let w := (box a).card • z
  refine ⟨fun x => w + rimFlow B a N x,
    fun x y e => congrArg (w + ·) (rimFlow_outside B ha x y e),?_⟩
  have h₀ := NormLE.sum (box a) hk fun v _ => hB.shift hh v
  simp only [map_sub,map_add,map_smul,Meet.Restart.Layer.translate_one,sum_sub_distrib,
    sum_add_distrib,sum_const,← smul_assoc] at h₀
  rw [← expand_bulk hh F (by omega : a+s ≤ N),← expand_rimFlow hh B hN] at h₀
  have h₁ := h₀.mono (M := P.err (i+1)) (by
    rw [← P.err_next]
    exact mul_le_mul_of_nonneg_right hw.volume (P.err_nonneg _))
  have he : (Hilbert.tests q).expand (box N) (fun x => w + rimFlow B a N x) =
      w • (Hilbert.tests q).one + (Hilbert.tests q).expand (box N) (rimFlow B a N) := by
    rw [add_comm (w • _),← expand_offset]
    exact congrArg _ (funext fun _ => add_comm ..)
  rw [← he,(Hilbert.tests q).expand_sub] at h₁
  exact h₁.word hk hq

theorem Gauge.grouped (h : Gauge P hh k i (trimmed P f s - trimmed P g s - trimmed P H s))
    (hq : ∀ S x, 0 < entries q S x) (hk : 1 ≤ k)
    (hw : Within P (combine a m)) (ha : n+s+1 ≤ a) (hN : a+s+1 ≤ N) :
    ∃ J : Word (Word A m) N → ℝ, Outside n J ∧
      Moment (blockTable q hq m N) k (P.err (i+1)) (fun x =>
        bulk a (fun z => localBlock P m s f z - localBlock P m s g z) x -
          bulk a (localBlock P m s H) x - J x) := by
  have hi {r u : ℕ} (hu : r+s+1 ≤ u) : combine r m+s+1 ≤ combine u m := by
    have he := Nat.mul_le_mul_right (Stress.Fixed.Construction.Mesh.Root.Block.width m) hu
    rw [Nat.add_mul,Nat.add_mul] at he
    have hw' := child_room m s
    have hw₀ := Stress.Fixed.Construction.Mesh.Root.Block.width_pos m
    unfold combine at *
    omega
  obtain ⟨J,hJ,hE⟩ := h.outside hq hk hw (hi ha) (hi hN)
  refine ⟨J ∘ (group A N m).symm,fun x y e => hJ _ _ (ungroup_agrees e),?_⟩
  rw [← (block_image q hq m N).moment]
  refine hE.dom fun x => le_of_eq (congrArg abs ?_)
  have hs : a+s ≤ N := by omega
  simp only [bulk_sub,grouped_bulk P f hs,grouped_bulk P g hs,grouped_bulk P H hs,
    Function.comp_apply,Equiv.symm_apply_apply,Pi.sub_def]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Balance
end
