module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Terminal.Increment
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Tauto

/-! The relative entropy of the large exterior cancels between the chart term and the reverse cut. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Terminal

open Finset
open Refined.Valuation (Grid corrected corrected_eq edge_eq four observed)
open Refined.Parity (Far Tested cost changeAt single outerInfo)
open Refined.Refinement (Ignores)
open UniqueCFT.Entropy.PulseWord.Algebra (chargeAt)
open scoped ENNReal

variable {ι : Type*} [DecidableEq ι] [Fintype ι] {F E W L : Finset ι} {q : Grid ι}
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : Finset ι → VonNeumannAlgebra H} {x Ω : H} {wide : ι → ι → Prop}
    {f : Finset ι → ℝ}

theorem decompose (t : Tested M x Ω wide f) (hm : Ignores L M) (hf : Ignores L f)
    (he : F ⊆ E) (hl : E ⊆ L) (hw : W ⊆ L) (hg : E \ F ⊆ W)
    (hd : Far wide q (F \ W) (E \ F)) (hd' : Far wide q ((L \ W) \ E) (E \ F)) :
    2 * (single M x Ω q f E - single M x Ω q f F) =
      (q.energy f (W ∩ E) - q.energy f (W ∩ F) -
        (q.energy f (W \ F) - q.energy f (W \ E))) -
      gain M x Ω (W ∩ F) (W ∩ E) (F \ W) +
      gain M x Ω (W \ E) (W \ F) ((L \ W) \ E) +
      ((outerInfo M x E - outerInfo M x F) - (outerInfo M Ω E - outerInfo M Ω F)) +
      2 * (cost M x Ω E - cost M x Ω F) -
      (cost M x Ω (W ∩ E) - cost M x Ω (W ∩ F)) +
      (cost M x Ω (W \ F) - cost M x Ω (W \ E)) := by
  have h₁ := increment t he hg hd
  obtain ⟨ha,hb,hc,hdiff⟩ := opposed he hl hw
  have h₂ := increment (W := W) (F := L \ E) (E := L \ F) t
    (fun _ hi => mem_sdiff.mpr ⟨(mem_sdiff.mp hi).1,fun h => (mem_sdiff.mp hi).2 (he h)⟩)
    (by rw [ha]; exact hg) (q := q) (by rw [ha,hdiff]; exact hd')
  rw [hb,hc,hdiff] at h₂
  have aux (A : Finset ι) : Aᶜ ∩ L = (L \ A) ∩ L := by
    ext i
    simp only [mem_inter,mem_sdiff,mem_compl]
    tauto
  have e := hf.energy q
  have c := hm.cost x Ω
  rw [Parity.single,mul_sub,corrected_eq,corrected_eq,edge_eq,edge_eq,
    e.eq (aux E),e.eq (aux F),c.eq (aux E),c.eq (aux F),Pi.sub_apply,Pi.sub_apply]
  linarith only [h₁,h₂]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Terminal
end
