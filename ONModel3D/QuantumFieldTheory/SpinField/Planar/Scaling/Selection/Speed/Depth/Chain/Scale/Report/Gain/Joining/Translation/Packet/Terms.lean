module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Append
import Mathlib.Data.Fintype.BigOperators

/-! Keep track separately of the available number of terms and the dimension of the terminal multilinear maps. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Packet

open Reference Finset
open scoped Classical Topology


variable {d e h l k n : ℕ} {B c x y : ℝ}

def Terms (l d : ℕ) (B c : ℝ) (n : ℕ) (x y : ℝ) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (u v : I → ℝ), Fintype.card I ≤ n ∧
    x = ∑ i, u i ∧ y = ∑ i, v i ∧ ∀ i, Term l d B c (u i) (v i)

theorem Terms.increase (ht : Terms l d B c k x y) (hk : k ≤ n) : Terms l d B c n x y := by
  obtain ⟨I,F,u,v,h',hs⟩ := ht
  exact ⟨I,F,u,v,h'.trans hk,hs⟩

theorem Terms.early (ht : Terms l d B c n x y) (hn' : n ≤ Fintype.card (Code l d h)) :
    Early l d h B c x y := by
  obtain ⟨I,F,u,v,hn,rfl,rfl,hs⟩ := ht
  let : Fintype I := F
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le (hn.trans hn')
  exact .pair f f.injective u v hs

theorem Terms.add {I : Type} {w : I → ℕ} {u v : I → ℝ}
    (S : Finset I) (ht : ∀ i ∈ S, Terms l d B c (w i) (u i) (v i)) :
    Terms l d B c (∑ i ∈ S, w i) (∑ i ∈ S, u i) (∑ i ∈ S, v i) := by
  choose J hj a b hu ha hb he using fun i : ↥S => ht i i.property
  let : ∀ i, Fintype (J i) := hj
  refine ⟨Σ i, J i,inferInstance,fun p => a p.1 p.2,fun p => b p.1 p.2,?_,?_,?_,
    fun p => he p.1 p.2⟩
  · rw [Fintype.card_sigma,← Finset.sum_coe_sort S w]
    exact sum_le_sum fun i _ => hu i
  · rw [Fintype.sum_sigma,← Finset.sum_coe_sort]
    exact sum_congr rfl fun i _ => ha i
  rw [Fintype.sum_sigma,← Finset.sum_coe_sort]
  exact sum_congr rfl fun i _ => hb i

theorem to_terms (he : e ≤ d) (hb : 0 ≤ B) (ht : Early l e h B c x y) :
    Terms l d B c (Fintype.card (Code l e h)) x y := by
  obtain ⟨I,F,u,v,hn,hx,hy,hp⟩ := ht.witness
  refine ⟨I,F,u,v,hn,hx,hy,fun i => ?_⟩
  induction he with
  | refl => exact hp i
  | step _ ih => exact ih.raise hb

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Packet
end
