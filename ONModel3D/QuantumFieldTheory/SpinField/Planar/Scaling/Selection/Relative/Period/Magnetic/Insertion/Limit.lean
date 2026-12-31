module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Value
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! A finite part is an ordinary limit whenever it agrees asymptotically with a second cutoff on every cofinal sequence. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Insertion


open Filter
open UniqueCFT.Rigidity.Ward (average average_cons difference_apply)
open scoped Topology

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x : ℕ → E} {h : ℝ → E} {a : E}

def Matches (h : ℝ → E) (x : ℕ → E) : Prop :=
  ∀ N : ℝ → ℕ, Tendsto N (𝓝[>] 0) atTop →
    Tendsto (fun t => h t - x (N t)) (𝓝[>] 0) (𝓝 0)

theorem Matches.average_of (hm : Matches h x) {l : List ℝ} (hl : 1 ∉ l) :
    Matches h (average l x) := by
  induction l generalizing x with
  | nil => exact hm
  | cons q l ih =>
    obtain ⟨hq,hl⟩ := not_or.mp (mt List.mem_cons.mpr hl)
    rw [average_cons]
    refine ih ?_ hl
    intro N hN
    have ht := ((hm (fun t => N t + 1) ((tendsto_add_atTop_nat 1).comp hN)).sub
      ((hm N hN).const_smul q)).const_smul (1-q)⁻¹
    rw [smul_zero,sub_zero,smul_zero] at ht
    refine ht.congr fun t => ?_
    rw [Pi.smul_apply,difference_apply,smul_sub q,sub_sub_sub_comm]
    rw [show h t - q • h t = (1-q) • h t by rw [sub_smul,one_smul],
      smul_sub,inv_smul_smul₀ (sub_ne_zero.mpr hq)]

theorem Value.limit (hv : Value x a) (hm : Matches h x) : Tendsto h (𝓝[>] 0) (𝓝 a) := by
  obtain ⟨l,hl,hv⟩ := hv
  let N := fun t : ℝ => ⌊t⁻¹⌋₊
  have hn : Tendsto N (𝓝[>] 0) atTop := tendsto_nat_floor_atTop.comp tendsto_inv_nhdsGT_zero
  have ht := (hm.average_of hl N hn).add (hv.comp hn)
  simpa only [Function.comp_apply,sub_add_cancel,zero_add] using ht

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Insertion
end
