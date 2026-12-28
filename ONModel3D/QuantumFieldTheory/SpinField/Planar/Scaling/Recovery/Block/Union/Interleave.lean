module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Union.Definition
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Generate

/-! Interleave a generating record for the union with the given
regional records. This works also for an empty family or for overlapping
regions. A fixed finite report from each region occurs in a finite
prefix of the combined record. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Union

open Critical Filter MeasureTheory QFTInfra.Foundation

variable {I : Type} {D : I → Set (Point 2)} {μ : FieldLaw 2}
    {b : I → ℕ → Cut} {c : ℕ → Cut}

theorem interleave [Countable I] (hb : ∀ i, Generates (D i) μ (b i)) :
    ∃ c : ℕ → Cut, Generates (⋃ i, D i) μ c ∧
      ∀ i j, ∃ k, c k = b i j := by
  obtain ⟨a,ha⟩ := Block.generates (⋃ i, D i) μ
  obtain ⟨p,hp⟩ := exists_surjective_nat (ℕ ⊕ (I × ℕ))
  choose q hq using hp
  let c (k : ℕ) := Sum.elim a (Function.uncurry b) (p k)
  refine ⟨c,⟨fun k => ?_,fun f hf => ?_⟩,fun i j => ?_⟩
  · dsimp only [c]
    cases p k with
    | inl j => exact ha.1 j
    | inr ij =>
      have h := (hb ij.1).1 ij.2
      exact ⟨⟨h.1.1,h.1.2.trans (Set.subset_iUnion D ij.1)⟩,h.2⟩
  · obtain ⟨g,hg,he⟩ := ha.2 f hf
    let u (w : ℕ → Bool) (j : ℕ) := w (q (.inl j))
    have hm : Measurable u := Measurable.of_eval fun _ => measurable_pi_apply _
    have hu (ω : Field 2) : u (bits c ω) = bits a ω := by
      funext j
      simp only [u,bits,c,hq,Sum.elim_inl]
    refine ⟨g ∘ u,hg.comp hm,?_⟩
    filter_upwards [he] with ω hω
    exact (congrArg g (hu ω)).trans hω
  · exact ⟨q (.inr (i,j)),by simp only [c,hq,Sum.elim_inr,Function.uncurry_apply_pair]⟩

theorem cofinal [Finite I] (hc : ∀ i j, ∃ k, c k = b i j) (j : ℕ) :
    ∀ᶠ k : ℕ in atTop, ∀ {Ω : Type} (F : Ω → Field 2),
      MeasurableSpace.comap (fun σ i => Cell.read (b i) j (F σ)) inferInstance ≤
        MeasurableSpace.comap (fun σ => Cell.read c k (F σ)) inferInstance := by
  choose q hq using hc
  have hu : ∀ᶠ k : ℕ in atTop, ∀ i, ∀ l : Fin j, q i l.val < k :=
    eventually_all.mpr fun i => eventually_all.mpr fun l => eventually_gt_atTop (q i l.val)
  filter_upwards [hu] with k hk Ω F
  let f (r : Cell.Row k) (i : I) (l : Fin j) := r ⟨q i l.val,hk i l⟩
  have hm : Measurable f :=
    Measurable.of_eval fun _ => Measurable.of_eval fun _ => measurable_pi_apply _
  have e : (fun σ i => Cell.read (b i) j (F σ)) = f ∘ (fun σ => Cell.read c k (F σ)) := by
    funext σ i l
    simp only [Function.comp_apply,f,Cell.read,bits,hq]
  rw [e]
  exact (hm.comp (comap_measurable _)).comap_le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Union
