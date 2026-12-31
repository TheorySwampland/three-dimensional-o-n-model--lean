module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Finite.Table
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Contact.Limit.Follow
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Passage.Average
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Trial.Iteration.Channel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Trial.Iteration.Uniform
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Reflect.Window.Standing

/-! Pass the full positive part to the stationary law, retaining
the threshold and the coefficient. Take constant spatial arrays
in the finite experiment comparison. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Passage

open Filter Finset Reference
open Recovery.Letter (Word)
open Carrier.Contact (Words)
open scoped Topology Classical

section

open Trial (Whole)

variable {A : Type} [Nonempty A] [Fintype A] [MeasurableSpace A]
    {ι : Type*} {l : Filter ι} {p : ι → Letters A} {q : Letters A}
    {f : ι → ∀ s, Word A s → ℝ} {g : ∀ s, Word A s → ℝ}
    {M C₀ L₀ k L m r n R : ℕ} {η K c : ℝ}

theorem whole [l.NeBot] (hp : Words l p q) (hq : ∀ S x, 0 < entries q S x)
    (hf : ∀ s y, Tendsto (fun i => f i s y) l (𝓝 (g s y)))
    (h : ∀ᶠ i in l, Whole (p i) (f i) M C₀ L₀ K k c) :
    Whole q g M C₀ L₀ K k c := by
  have ht : Seed.Arrives l (fun i _ s => entries (p i) (box s)) q := fun _ s y => hp (box s) y
  intro L hL R hR
  refine ht.bill (Y := fun i _ => f i) (F := fun _ => g) (v := 0) (M := M) (L := L) (R := R)
    hq (fun _ => hf) ?_
  filter_upwards [h] with i hi B hB ξ he
  exact hi L hL R hR B hB ξ ⟨he.1,he.2.1,he.2.2.1,he.2.2.2⟩

end

/-! Choose every scale, including the lower threshold, before
the microscopic and stationary laws. The positive-part bound is
retained at all finite levels and at their common limit. -/

section

open Trial (Whole Settings Linked)
open Recovery.Letter.Restart.Symmetry (Group3)
open Carrier.Tier (average Symmetric)
open Stress.Fixed.Construction.Mesh.Root.Block (width)

variable {U V : Type} [Nonempty U] [Fintype U] [MeasurableSpace U] [MeasurableSingletonClass U]
    [Nonempty V] [Fintype V] [MeasurableSpace V] [MeasurableSingletonClass V]

theorem linked_whole (a₀ a : Settings) (M' C₀ L₀ k₀ : ℕ) {K₀ c₀ : ℝ} {m : ℕ}
    (hb : 3 ≤ width m) (hK : 0 ≤ K₀) (hc : 0 < c₀) :
    ∃ M ≥ (3:ℕ), ∃ C L : ℕ, ∃ K : ℝ, ∃ k : ℕ, ∃ d > (0:ℝ),
      ∀ (β : Group3 →* Equiv.Perm V) (p : Letters U) (F : ∀ s, Word U s → ℝ)
        (q : ℕ → Letters V) (G : ℕ → ∀ s, Word V s → ℝ),
      Whole p F M' C₀ L₀ K₀ k₀ c₀ →
      Linked a₀ 0 p F (q 0) (G 0) →
      (∀ j, Linked a m (q j) (average β (G j)) (q (j+1)) (G (j+1))) →
      Homogeneous p → (∀ j, Homogeneous (q j)) → (∀ j S x, 0 < entries (q j) S x) →
      (∀ j, Symmetric β (q j)) → ∀ j, Whole (q j) (G j) M C L K k d := by
  obtain ⟨M₁,hM₁,h₁⟩ := a₀.transfer 0
  obtain ⟨M₂,_,h₂⟩ := a.transfer m
  let M := max M' (max M₁ M₂)
  have hm : M' ≤ M := le_max_left _ _
  have hm₁ : M₁ ≤ M := (le_max_left _ _).trans (le_max_right _ _)
  have hm₂ : M₂ ≤ M := (le_max_right _ _).trans (le_max_right _ _)
  obtain ⟨C₁,L₁,K₁,hK₁,c₁,hc₁,ht⟩ := h₁ M hm₁
  obtain ⟨C₂,L₂,K₂,_,c₂,hc₂,hs⟩ := h₂ M hm₂
  have hK' : 0 ≤ max K₁ K₂ := hK₁.trans (le_max_left _ _)
  obtain ⟨C,L,K,k,d,hd,hw⟩ := Trial.uniform (U := U) (V := V) M' M C₀ L₀
    (max M (max C₁ C₂)) (max L₁ L₂) hb k₀ hK hK' hc (lt_min hc₁ hc₂)
  refine ⟨M,hM₁.trans hm₁,C,L,K,k,d,hd,?_⟩
  intro β p F q G hseed hfirst hrest hp hh hpos hsym
  refine hw p F q G hseed ?_ (fun j => ?_)
  · exact (ht hm hp (hh 0) (hpos 0) hfirst).relax
      ((le_max_left _ _).trans (le_max_right _ _)) (le_max_left _ _)
      (le_max_left _ _) hK' (min_le_left _ _)
  · refine transfer_average (hsym j) (by omega) (le_max_left _ _) ?_
    exact (hs le_rfl (hh j) (hh (j+1)) (hpos (j+1)) (hrest j)).relax
      ((le_max_right _ _).trans (le_max_right _ _))
      (le_max_right _ _) (le_max_right _ _) hK' (min_le_right _ _)

end

/-! A uniform lower threshold for all stationary laws in the
comparison sequence. It precedes the choice of the reference. -/

section

variable {A : Type} [Nonempty A] [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {l : Filter ℕ} {z : ℕ → Letters A} {G : ℕ → ∀ s, Word A s → ℝ}
    {M C₀ L₀ k : ℕ} {K c : ℝ}

theorem trials (hM : 3 ≤ M) (hc : 0 < c)
    (hh : ∀ᶠ i in l, Homogeneous (z i)) (hp : ∀ᶠ i in l, ∀ S x, 0 < entries (z i) S x)
    (h : ∀ᶠ i in l, Trial.Whole (z i) (G i) M C₀ L₀ K k c) :
    Reflect.Window.Trials l z G := by
  refine ⟨Trial.allowance M C₀ K,Trial.allowance_pos _ _ _,k,c/2,half_pos hc,max 1 L₀,?_⟩
  filter_upwards [hh,hp,h] with i hi hi' hw L m r n R hL hm hn hr
  exact hw.trial hi hi' hM (by omega) (by omega) hm hn hr

end

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Passage
end
