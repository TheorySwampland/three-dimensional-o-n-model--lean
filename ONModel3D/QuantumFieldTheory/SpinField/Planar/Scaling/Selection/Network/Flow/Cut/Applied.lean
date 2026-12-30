module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Cut.Uniform
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Cut.Finite
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Cut.Removal

/-! Two reference gaps and one high finite expansion give uniform power estimates on bounded window tests. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Cut

open Filter MeasureTheory
open scoped InnerProductSpace

variable {κ I E P W Ω : Type*} [Fintype κ] [MeasurableSpace Ω]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {H : I → Type*}
    [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℝ (H i)] [∀ i, CompleteSpace (H i)]
    {l : Filter I} [l.NeBot] {r q θ θe : ℝ} {T : ∀ i, H i →L[ℝ] H i} {T₀ : E →L[ℝ] E}
    {u : ∀ i, P → H i} {u₀ : P → E} {c d : κ → P}
    {μ : I → Measure Ω} {test : ∀ i, (Ω → ℝ) → H i → Prop}
    {X : I → W → Ω → ℝ} {z : ∀ i, W → H i} {z₀ : W → E}
    {v : ∀ i, H i} {A : ∀ i, Submodule ℝ (H i)}

theorem Stable.bounded (h : Stable l r T T₀ u u₀ c d) (hw : Window l u u₀ μ test X z z₀)
    (hr : 0 < r) (hq : r < q) (hq' : q < 1) (hθ : r < θ) (he : r < θe)
    (ht₀ : Removal T₀ u₀ q (fun _ => True))
    (hv₀ : Removal T₀ u₀ θ (Silent l u v fun _ => ⊤))
    (hp₀ : Removal T₀ u₀ θe (Silent l u v A))
    (hx : ∀ᶠ i in l, T i (v i) = v i) (hi : ∀ᶠ i in l, ∀ a ∈ A i, T i a ∈ A i) :
    ∃ (m : ℕ) (L C : ℝ) (f : ∀ i, Fin m → H i), 0 ≤ L ∧ 1 ≤ C ∧
      ∀ᶠ i in l, Estimate (T i) (v i) (A i) (f i) q θ θe L C ∧
        ∀ j, Bounded (test i) L (f i j) := by
  obtain ⟨m,x,w,_,ht⟩ := ht₀
  obtain ⟨_,y,s,hsy,hv⟩ := hv₀
  obtain ⟨_,b,t,hsb,hp⟩ := hp₀
  obtain ⟨q₀,hq₀,h₀⟩ := exists_between (max_lt hq ht)
  obtain ⟨hrq,htq⟩ := max_lt_iff.mp hq₀
  obtain ⟨ε,hε,hf⟩ := h.estimates hr hrq h₀ hq' hθ he htq hv hp hx hi
    (Silent.kills hsy s) (Silent.kills hsb t)
  obtain ⟨L,hL,f,hf'⟩ := hw.finite (fun p => h.pair p p) x hε
  obtain ⟨C,hC,hest⟩ := hf L hL f (hf'.mono fun _ hu j => (hu j).2)
  exact ⟨m,L,C,f,hL,hC,hest.and (hf'.mono fun _ hu j => (hu j).1)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Cut
end
