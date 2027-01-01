module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Expansion.Exterior
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Update.Ring.Physical
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Restart.Layer.Mean
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-! A translation difference on the input law changes the finite
energy only by an exterior function, up to a controlled moment. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Overlap

open Finset MeasureTheory Reference UniqueCFT.Report
open Recovery.Letter (Word)
open Recovery.Layer.Band.Tree (combine extract le_combine)
open Chain.Scale.Report.Gain.Carrier
open Chain.Scale.Report.Gain.Carrier.Balance
open Chain.Scale.Report.Gain.Carrier.Feedback (summed)
open Meet.Reading (Hilbert)
open Meet.Taylor (table)
open Real (exp)
open Actual.Update (Layers)
open scoped Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {P : Precision} {q : Letters A} {hq : ∀ S x, 0 < entries q S x}
    {hh : Homogeneous q} {m s n a N k d : ℕ} {δ D b M : ℝ}
    {H V : Layers A}

theorem wall (hq : ∀ S x, 0 < entries q S x)
    (hk : 2 ≤ k) (hδ : 0 < δ) (hD : D ≤ P.H)
    (hV : Decays q ((P.reserve+1)*k) δ D V)
    (hH : Decays q ((P.reserve+1)*k) δ D H)
    (hb : 0 < b) (hM : M*exp (-(b*s)) ≤ P.E)
    (he : exp (-(δ*s)) ≤ P.E) (hs : 1 ≤ s) (hw : Within P N)
    (ha : n+s+1 ≤ a) (hN : a+s+1 ≤ N)
    (hZ : Couple.Shifts hh k b M (summed q V - summed q H)) :
    ∃ J : Word A N → ℝ, Outside n J ∧
      Moment (table q hq (box N)) k (3*P.err 4)
        (fun x => bulk a (trimmed P V s) x - bulk a (trimmed P H s) x - J x) := by
  have hk' : 1 ≤ k := by omega
  have h := hw.lower (by omega : s ≤ N)
  have h₁ := trim_origin hq hk hδ hD hV h.length he
  have h₂ := trim_origin hq hk hδ hD hH h.length he
  have h₃ := h₁.sub h₂ hk'
  rw [sub_sub_sub_comm] at h₃
  obtain ⟨z,Z,hZ,hEq⟩ := hZ
  have hu := partial_flow hh hk hb hM hs h hZ
  change summed q V - summed q H =
    z • (Hilbert.tests q).one + flow hh (fun u => summed q (Z u)) at hEq
  rw [hEq] at h₃
  let B (u : ↥(box 1)) := partialWord (Z u) s
  let F := trimmed P V s - trimmed P H s
  have hB : NormLE q k (3*P.err 3) ((Hilbert.tests q).expand (box s) F -
      (z • (Hilbert.tests q).one + flow hh (fun u => (Hilbert.tests q).expand (box s) (B u)))) := by
    have ha' := h₃.reverse.add hu hk'
    convert ha'.mono (M := 3*P.err 3)
      (by linarith only [P.err_mono (by decide : 2 ≤ 3)]) using 1
    unfold F B
    rw [(Hilbert.tests q).expand_sub]
    abel
  let w := (box a).card • z
  refine ⟨fun x => w + rimFlow B a N x,
    fun x y e => congrArg (w + ·) (rimFlow_outside B ha x y e),?_⟩
  have h₀ := NormLE.sum (box a) hk' fun v _ => hB.shift hh v
  simp only [map_sub,map_add,map_smul,Meet.Restart.Layer.translate_one,sum_sub_distrib,
    sum_add_distrib,sum_const,← smul_assoc] at h₀
  rw [← expand_bulk hh F (by omega : a+s ≤ N),← expand_rimFlow hh B hN] at h₀
  have h₄ := h₀.mono (M := 3*P.err 4) (by
    rw [← P.err_next 3,mul_left_comm (3:ℝ)]
    exact mul_le_mul_of_nonneg_right (hw.lower (by omega : a ≤ N)).volume
      (mul_nonneg (by norm_num) (P.err_nonneg _)))
  have ho : (Hilbert.tests q).expand (box N) (fun x => w + rimFlow B a N x) =
      w • (Hilbert.tests q).one + (Hilbert.tests q).expand (box N) (rimFlow B a N) := by
    rw [add_comm (w • _),← expand_offset]
    exact congrArg _ (funext fun _ => add_comm ..)
  rw [← ho,(Hilbert.tests q).expand_sub] at h₄
  simp_rw [← bulk_sub]
  exact h₄.word hk' hq

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Overlap
end
