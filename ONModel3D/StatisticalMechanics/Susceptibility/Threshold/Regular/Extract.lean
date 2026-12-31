module

public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Regular.Derivative
public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Direction.Convergence

/-! Subsequence extraction for a single separated kernel. Reindexing
allows the same lattice spacings for both readings and both insertions. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Regular

open Filter Direction
open PhaseDiagram.Decay.Tensor (corner)
open scoped Topology

variable {R u : ℕ → ℕ} {M : ℕ → PairTable} {G : ℕ → TripleTable}

theorem pair_extract {A : ℕ → Pair} (hR : Tendsto R atTop atTop)
    (hp : ∀ x z, x ≠ z → PairPatch R M x z)
    (he : ∀ᶠ i in atTop, ∀ x z, A i x z = M i (corner (R i) x) (corner (R i) z))
    (hu : Tendsto u atTop atTop) :
    ∃ v : ℕ → ℕ, StrictMono v ∧ ∃ m : Pair,
      PairLimit (A ∘ u ∘ v) m ∧
      ∀ x z, x ≠ z → DifferentiableAt ℝ (fun y => m y z) x := by
  let S : Set (Point × Point) := {p | p.1 ≠ p.2}
  have ho : IsOpen S := isOpen_ne_fun continuous_fst continuous_snd
  have hh : ∀ p ∈ S, Local (readPair R M ∘ u) p := fun p h =>
    ((hp p.1 p.2 h).local_bound hR).reindex hu
  obtain ⟨v,hv,f,hf⟩ := subsequence ho hh
  refine ⟨v,hv,Function.curry f,?_,?_⟩
  · intro x z hxz
    refine (hf (x,z) hxz).congr' ?_
    filter_upwards [tendsto_fst.eventually ((hu.comp hv.tendsto_atTop).eventually he)]
      with p h
    exact (h _ _).symm
  intro x z hxz
  have h := hu.comp hv.tendsto_atTop
  refine ((hp x z hxz).reindex h).differentiable (hR.comp h) hxz fun y hy => ?_
  exact (hf (y,z) hy).comp (tendsto_id.prodMk tendsto_const_nhds)

theorem triple_extract {A : ℕ → Triple} (hR : Tendsto R atTop atTop)
    (hp : ∀ y x z, x ≠ z → y ≠ x → y ≠ z → TriplePatch R G y x z)
    (he : ∀ᶠ i in atTop, ∀ y x z, A i y x z =
      G i (corner (R i) y) (corner (R i) x) (corner (R i) z))
    (hu : Tendsto u atTop atTop) :
    ∃ v : ℕ → ℕ, StrictMono v ∧ ∃ f : Triple, TripleLimit (A ∘ u ∘ v) f := by
  let S : Set (Point × Point × Point) := {p | p.2.1 ≠ p.2.2 ∧ p.1 ≠ p.2.1 ∧ p.1 ≠ p.2.2}
  have ho : IsOpen S := (isOpen_ne_fun (continuous_fst.comp continuous_snd)
    (continuous_snd.comp continuous_snd)).inter
    ((isOpen_ne_fun continuous_fst (continuous_fst.comp continuous_snd)).inter
      (isOpen_ne_fun continuous_fst (continuous_snd.comp continuous_snd)))
  have hh : ∀ p ∈ S, Local (readTriple R G ∘ u) p := fun p h =>
    ((hp p.1 p.2.1 p.2.2 h.1 h.2.1 h.2.2).local_bound hR).reindex hu
  obtain ⟨v,hv,f,hf⟩ := subsequence ho hh
  refine ⟨v,hv,fun y x z => f (y,x,z),?_⟩
  intro y x z hxz hyx hyz
  refine (hf (y,x,z) ⟨hxz,hyx,hyz⟩).congr' ?_
  filter_upwards [tendsto_fst.eventually ((hu.comp hv.tendsto_atTop).eventually he)]
    with p h
  exact (h _ _ _).symm

theorem reindex_pair {A : ℕ → Pair} {m : Pair}
    (h : PairLimit A m) (hu : Tendsto u atTop atTop) : PairLimit (A ∘ u) m :=
  fun x z hxz => (h x z hxz).comp ((hu.comp tendsto_fst).prodMk tendsto_snd)

theorem reindex_triple {A : ℕ → Triple} {f : Triple}
    (h : TripleLimit A f) (hu : Tendsto u atTop atTop) : TripleLimit (A ∘ u) f :=
  fun y x z hxz hyx hyz =>
    (h y x z hxz hyx hyz).comp ((hu.comp tendsto_fst).prodMk tendsto_snd)

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Regular
