module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Symmetry.Limit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Symmetry.Trials
import Mathlib.Tactic.Ring

/-! # The magnetic image is the fixed space of the local symmetry group -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Symmetry

open UniqueCFT.Geometry.Wedge (Motion conjugate)
open scoped InnerProductSpace


open Filter
open scoped Topology

variable {H E : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {Ω : H} {M : Set ℂ → VonNeumannAlgebra H} {D : VonNeumannAlgebra H}
    {j : E →ₗᵢ[ℂ] H}

private theorem retained {A B : H →L[ℂ] H} {δ : ℝ} {ι : Type}
    (h : Ambient Ω M) (t : ι → Trial Ω M D A δ) {V : Ultrafilter ι}
    (c : Condition Ω M V (fun i => (t i).ξ)) (ha : Local M A) (hb : Local M B)
    (hAB : Carries V (fun i => (t i).ξ) (fun i => (t i).u) A B) :
    δ ≤ ‖B Ω - A Ω‖^2 := by
  have hm := c.local_norm h (hb.sub ha h.generated)
  unfold Carries Tracks at hAB
  have ht := (hAB.add hm).pow 2
  rw [zero_add,sub_apply] at ht
  refine ge_of_tendsto' ht (fun i => (t i).moved.trans ?_)
  refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
  exact norm_sub_le_norm_sub_add_norm_sub _ (B (t i).ξ) _

/-- The common fixed vectors of the full local symmetry group are
precisely the magnetic vectors. The finite frame test is required only
for the inclusion from left to right. -/
theorem Magnetic.fixed_iff (m : Magnetic Ω M j D)
    (h : Ambient Ω M) (f : Frames Ω M j D) (x : H) :
    (∀ u : stabilizer M j, u.val x = x) ↔ x ∈ Set.range j := by
  refine ⟨fun hx => ?_, fun hx u => (mem_stabilizer.mp u.property).1 _ hx⟩
  by_contra hne
  obtain ⟨A,δ,hA,_,hd,ι,t,V,hr,c,hp,hn⟩ := trials h m f x hne
  obtain ⟨v,hv,he⟩ := symmetry h m c hp hn (fun i => (t i).fixed) hr
    (fun i => (t i).forward) (fun i => (t i).backward) (fun i => (t i).mem)
  obtain ⟨B,hB,hAB⟩ := hp.lift h c hA
  have hh := retained h t c hA hB hAB
  have hz : v x = x := hx ⟨v,hv⟩
  have hsmall : ‖B Ω - A Ω‖ ≤ 2*‖x-A Ω‖ := by
    have heq : ‖B Ω - x‖ = ‖x-A Ω‖ := by
      rw [← he hA hB hAB,norm_sub_rev]
      exact (congrArg (fun z => ‖z - v (A Ω)‖) hz.symm).trans
        (by rw [← map_sub,v.norm_map])
    rw [two_mul]
    exact (norm_sub_le_norm_sub_add_norm_sub _ x _).trans (by rw [heq])
  exact hd.not_ge (hh.trans ((pow_le_pow_left₀ (norm_nonneg _) hsmall 2).trans_eq (by ring)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Symmetry
end
