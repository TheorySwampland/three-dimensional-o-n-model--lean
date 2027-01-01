module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Signal.Vector
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Signal.Linear
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Plate.Fixed
import Mathlib.Tactic.Positivity

/-! A signed combination of conditional fees uses just one row. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Signal

open UniqueCFT.Geometry.Wedge (Motion conjugate)
open UniqueCFT.Modular (Cyclic)
open UniqueCFT.Entropy.PulseWord.Algebra hiding Cyclic
open Refined.Blend (Growth fee)
open Refined.Valuation (Cut observed)
open Refined.Cell (tile index Resolves algebra envelope wide sheets)
open Refined.Transverse (Circles Geometry pack_single)
open scoped InnerProductSpace ENNReal

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Ω x : H} {U : Motion H} {F : H → ℝ} {L : VonNeumannAlgebra H}
    {ι : Type} [DecidableEq ι] [Fintype ι] {M : Finset ι → VonNeumannAlgebra H}
    {S N A B : Finset ι} {f : Finset ι → ℝ} {test : ι → ι → Prop} {C : ℝ}

variable [TopologicalSpace.SeparableSpace H]

theorem atom (m : Parity.Bounded M Ω) (u : Cyclic L Ω) (v : Cyclic L.commutant Ω)
    (hf : U Ω = Ω) (hl : conjugate U L = L) (hm : ∀ E, conjugate U (M E) = M E)
    (hS : M S ≤ L) (h : Cut test (· ⊆ S) N A B) (hd : Disjoint A B)
    (hg : Growth L Ω (M N) (M B) (M A) C 30) (hc : 0 ≤ C) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ {β : Type} [Fintype β] {x z : β → H} (c : β → ℝ),
      (∀ i, Quarter.Pairs u v (x i) (z i) 1) → (∀ i, ‖x i‖ = 1) →
      ∀ f : β → Finset ι → ℝ, (∀ i, Restricted M (x i) Ω test S (f i)) →
        |Valuation.four (mix c f) N A B| ≤ D * ‖Scalar.center Ω U (total c z)‖ := by
  have hΩ := m.vacuum.unit
  have hi : join (join (M N) (M B)) (M A) ≤ L := by
    rw [← m.union,← m.union,Finset.union_assoc,Finset.union_comm B A,← Finset.union_assoc]
    exact (m.mono h.valid).trans hS
  obtain ⟨w,_,he⟩ := Match.conditional u v hΩ hg hc (m.triple h.left h.right hd) hi
  refine ⟨‖w‖, norm_nonneg _,?_⟩
  intro β inst x z c hp hx f t
  let : Nontrivial H := ⟨Ω,0,norm_ne_zero_iff.mp (hΩ.trans_ne one_ne_zero)⟩
  have hz : fee (M N) (M B) (M A) Ω Ω = (observed M Ω N A B).toReal := by
    simp only [fee,Form.conditional,Form.information,Read.Mix.direction_unit hΩ,
      hΩ,one_pow,one_mul,Blend.vacuum_reading _ hΩ,add_zero,sub_zero,observed,m.union]
  have ht (i : β) : Valuation.four (f i) N A B =
      fee (M N) (M B) (M A) Ω (x i) - fee (M N) (M B) (M A) Ω Ω := by
    have h₁ := Transfer.admissible ((hp i).square le_rfl le_rfl) hΩ (hx i) (by positivity)
    rw [((t i).prism (h₁.mono hΩ hS)).reads h,hx,one_pow,one_mul,hz]
    rfl
  rw [four]
  simp only [ht]
  rw [centered c hp hx hΩ hf hl he (fun i => Plate.flip m hf hm _ (hx i))]
  exact (Complex.abs_re_le_norm _).trans (norm_inner_le_norm ..)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Signal
end
