module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Belt.Atlas.Choice
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Congruence.Price
import Mathlib.Tactic.Linarith

/-! Every local comparison cut uses only the incoming chart and twelve extra circles on one of the two meshes. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Belt.Atlas

open Metric Set Filter
open Refined.Cell (chartRadius envelope)
open Refined.Congruence
open scoped Classical Topology

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : Set ℂ → VonNeumannAlgebra H} {a b i o d u δ R : ℝ} {c : ℂ}
    {K J : Finset (ℂ × ℝ)}

variable {E U A B : Set ℂ}

theorem trace (hk : u ∈ Ioo (1:ℝ) 2) (hi : U ⊆ envelope u)
    (ho : Dyadic.Original (envelope u) E K)
    (h : Section.Support (envelope u) E a d 12 U) :
    Drawn (list K straight a d) (K.card+12) U := by
  obtain ⟨J,hj,ha,hf⟩ := h
  let L := J.filter (fun j => j.2 ≤ 12)
  refine ⟨K ∪ L,(Finset.card_union_le ..).trans
    (Nat.add_le_add le_rfl ((Finset.card_filter_le ..).trans hj)),?_,?_⟩
  · intro j hh
    rcases Finset.mem_union.mp hh with hv|hv
    · exact .inl (.inl hv)
    obtain ⟨hv,hl⟩ := Finset.mem_filter.mp hv
    obtain ⟨hj,hp,k,he⟩ := ha j hv
    have ht : 0 < k := by
      by_contra! h
      have hk : k = 0 := Nat.eq_zero_of_le_zero h
      rcases he with he|he <;> simp [hk] at he <;> linarith only [hp,he]
    rcases he with he|he
    · exact .inl (.inr ⟨j.1,hj,k,ht,by rw [← he]; exact ⟨hp,hl⟩,Prod.ext rfl he⟩)
    exact .inr ⟨j.1,hj,k,ht,by rw [← he]; exact ⟨hp,hl⟩,Prod.ext rfl he⟩
  intro z hz
  rcases hf hz with h|h
  · obtain ⟨j,hj,hz⟩ := mem_iUnion₂.mp (ho.2 h)
    exact mem_iUnion₂.mpr ⟨j,Finset.mem_union.mpr (.inl hj),hz⟩
  obtain ⟨j,hj,hz'⟩ := mem_iUnion₂.mp h
  have hu := mem_closedBall_zero_iff.mp
    (closure_ball_subset_closedBall (closure_mono hi (frontier_subset_closure hz)))
  have hd : j.2 ≤ 12 := by
    have he := mem_sphere.mp hz'
    rw [dist_eq_norm] at he
    unfold Cell.chartRadius at hu
    linarith only [hu,he,hk.2,Section.axis_norm (ha j hj).1,norm_sub_le z j.1]
  exact mem_iUnion₂.mpr ⟨j,Finset.mem_union.mpr (.inr (Finset.mem_filter.mpr ⟨hj,hd⟩)),hz'⟩

theorem small (hk : u ∈ Ioo (1:ℝ) 2) (ho : Dyadic.Original (envelope u) E K)
    (hd : d ∈ Icc a (2*a)) (g : Catalog a R (list K straight a d))
    (h : Section.Cut (envelope u) E a d U A B) : Dyadic.Small (3*(K.card+12)) a R U A B := by
  have h₀ := trace hk ((subset_union_left.trans subset_union_left).trans h.inside) ho h.support₀
  have h₁ := trace hk ((subset_union_right.trans subset_union_left).trans h.inside) ho h.support₁
  have h₂ := trace hk (subset_union_right.trans h.inside) ho h.support₂
  refine ⟨h.open₀,h.open₁,h.open₂,h.inside.trans (ball_subset_ball ?_),
    h.left,h.right,?_,?_,g.supports h₀ h₁ h₂⟩
  · unfold Cell.chartRadius
    linarith only [hk.2]
  · intro z hz v hv
    have he := h.far z hz v hv
    rw [Section.distance,min_eq_left (by linarith only [hd.1] : a/8 ≤ d/8)] at he
    linarith only [he]
  intro z hz v hv
  have he := h.small z hz v hv
  rw [Section.size,max_eq_right hd.1] at he
  linarith only [he,hd.2]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Belt.Atlas
end
