module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Root.Overlay

/-! One relabelling for the superimposed tables suffices in both
insertion directions. Central inversion sends displacement u to -u
with no change to the insertion order. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root

open MeasureTheory
open QFTInfra.Lattice.MaximalCorrelation renaming translate → moveSpin

namespace Overlay

variable {Ω I : Type*} [DecidableEq I] {P : Overlay Ω I} {ω ω' : Ω}
    {f : I ≃ I} {e : Site ≃ Site} {τ : SpinConfiguration 2 → SpinConfiguration 2}

structure Relabel (P : Overlay Ω I) (ω ω' : Ω) (f : I ≃ I) (e : Site ≃ Site)
    (τ : SpinConfiguration 2 → SpinConfiguration 2) : Prop where
  anchor : ∀ i, P.anchor ω' (f i) = e (P.anchor ω i)
  color : ∀ i, P.color (f i) = P.color i
  rank : ∀ i, P.rank ω' (f i) = P.rank ω i
  table : ∀ i, P.table ω' (f i) = (P.table ω i).map f.toEmbedding
  read : ∀ i, ∀ S ⊆ P.table ω i, ∀ σ,
    P.read ω' (f i) (S.map f.toEmbedding) (τ σ) = P.read ω i S σ

namespace Relabel

variable (h : P.Relabel ω ω' f e τ)
include h

omit [DecidableEq I] in
theorem labels (u : Site) :
    P.labels ω' (e u) = (P.labels ω u).map f.toEmbedding := by
  ext j
  obtain ⟨i,rfl⟩ := f.surjective j
  refine Iff.trans ?_ (Finset.mem_map' f.toEmbedding (a := i)).symm
  rw [P.mem,P.mem,h.anchor,e.injective.eq_iff]

omit [DecidableEq I] in
theorem select_map (b : Bool) (S : Finset I) :
    P.select b (S.map f.toEmbedding) = (P.select b S).map f.toEmbedding := by
  unfold select
  rw [Finset.filter_map]
  refine congrArg _ (Finset.filter_congr fun i _ => ?_)
  change P.color (f i) = b ↔ _
  rw [h.color]

omit [DecidableEq I] in
theorem active (b : Bool) (i : I) :
    P.select b (P.table ω' (f i)) = (P.select b (P.table ω i)).map f.toEmbedding := by
  rw [h.table,h.select_map]

theorem read_update (b : Bool) (i : I) (S : Finset I)
    (hs : S ⊆ P.select b (P.table ω i)) (σ : SpinConfiguration 2) :
    (P.update b).read ω' (f i) (S.map f.toEmbedding) (τ σ) =
      (P.update b).read ω i S σ := by
  simp only [update,h.active,← Finset.map_union]
  exact h.read _ _ (Finset.union_subset (Finset.filter_subset _ _)
    (hs.trans (Finset.filter_subset _ _))) _

theorem change_eq (b : Bool) (i j : I) (σ : SpinConfiguration 2) :
    (P.update b).stage.change ω' (f i) (f j) (τ σ) =
      (P.update b).stage.change ω i j σ := by
  let S := P.select b (P.table ω i)
  have hm : f j ∈ (P.update b).active ω' (f i) ↔ j ∈ S := by
    rw [show (P.update b).active ω' (f i) = S.map f.toEmbedding from h.active b i]
    exact Finset.mem_map' _
  unfold Update.stage
  dsimp only
  by_cases hj : j ∈ S
  · have hp : earlier ((P.update b).active ω' (f i)) ((P.update b).rank ω') (f j) =
        (earlier S (P.rank ω) j).map f.toEmbedding := by
      rw [show (P.update b).active ω' (f i) = S.map f.toEmbedding from h.active b i]
      rw [earlier,earlier,Finset.filter_map]
      refine congrArg _ (Finset.filter_congr fun l _ => ?_)
      change P.rank ω' (f l) < P.rank ω' (f j) ↔ _
      rw [h.rank,h.rank]
    have hs : earlier S (P.rank ω) j ⊆ S := Finset.filter_subset _ _
    rw [ite_eq_left (hm.mpr hj),ite_eq_left (show j ∈ (P.update b).active ω i from hj)]
    simp only [increment,Pi.sub_apply,hp]
    rw [← show (insert j (earlier S (P.rank ω) j)).map f.toEmbedding =
      insert (f j) ((earlier S (P.rank ω) j).map f.toEmbedding) from Finset.map_insert _ _ _]
    rw [h.read_update b i _ (Finset.insert_subset_iff.mpr ⟨hj,hs⟩),h.read_update b i _ hs]
    rfl
  · rw [ite_eq_right (mt hm.mp hj),ite_eq_right (show j ∉ (P.update b).active ω i from hj)]
    rfl

end Relabel

theorem Relabel.translate {u : Site}
    (h : P.Relabel ω ω' f (Equiv.subRight u) (moveSpin u)) (b : Bool) :
    (P.update b).Covariant u ω ω' := by
  have h₀ : P.labels ω' (-u) = (P.labels ω 0).map f.toEmbedding := by
    simpa only [Equiv.subRight_apply,zero_sub] using h.labels 0
  have hu : P.labels ω' 0 = (P.labels ω u).map f.toEmbedding := by
    simpa only [Equiv.subRight_apply,sub_self] using h.labels u
  refine ⟨f,f,h₀,?_,?_⟩
  · change P.select b (P.labels ω' 0) = _
    rw [hu,h.select_map]
    rfl
  · intro i _
    refine ⟨h.active b i,?_,fun S hs σ => (h.read_update b i S hs σ).symm⟩
    intro j _ k _
    change P.rank ω' (f j) < P.rank ω' (f k) ↔ _
    rw [h.rank,h.rank]
    exact Iff.rfl

theorem Relabel.reflect
    (h : P.Relabel ω ω' f (Equiv.neg Site) (fun σ => σ ∘ Neg.neg))
    (b : Bool) (u : Site) (σ : SpinConfiguration 2) :
    (P.update b).stage.incoming ω' (-u) (σ ∘ Neg.neg) =
      (P.update b).stage.incoming ω u σ := by
  have h₀ : P.labels ω' 0 = (P.labels ω 0).map f.toEmbedding := by
    simpa only [Equiv.neg_apply,neg_zero] using h.labels 0
  have hu : P.labels ω' (- -u) = (P.labels ω (-u)).map f.toEmbedding := h.labels _
  change (∑ k ∈ P.select b (P.labels ω' 0), ∑ i ∈ P.labels ω' (- -u),
    (P.update b).stage.change ω' i k) (σ ∘ Neg.neg) =
    (∑ k ∈ P.select b (P.labels ω 0), ∑ i ∈ P.labels ω (-u), (P.update b).stage.change ω i k) σ
  rw [h₀,hu,h.select_map]
  simp only [Finset.sum_apply, Finset.sum_map]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => ?_
  exact h.change_eq b i k σ

end Overlay

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root
end
