module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Physical.Balance

/-! The full physical measurement and its separated approximation.
The same quantum gain that controls the lattice error bounds the
error of filling the open slit in the physical net. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Physical

open Filter Set
open scoped ENNReal
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep UniqueCFT.Entropy.Pulse
open UniqueCFT.Entropy.PulseWord.Algebra
open UniqueCFT.Geometry.Wedge (Net)
open Price (Shape)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H]
    {Ω : H} {P : Net H} {N : ℕ → ℝ} {S : Finset Sweep.Site → ℝ}
    {F G : Set ℂ} {R r d v ε : ℝ} {b : Prop}

theorem restore (h : Curve.PairTransfer S N Ω (planeNet P)) (hN : ∀ n, 0 < N n)
    (hs : Submodular S) (hΩ : ‖Ω‖ = 1)
    (hm : PlanarLocal (planeNet P)) (hc : ∀ r : ℝ, 0 < r → CircleCover (planeNet P) r)
    (hl : HorizontalRemoval P) (hr : PlanarRigid Ω (planeNet P))
    (hf : IsOpen F) (hf' : Sweep.Window F) (hg : IsOpen G) (hg' : Sweep.Window G)
    (hfg : Facing F G) (hgf : Facing G F)
    (g : Shape R r d b (F \ G) (F ∩ G) (G \ F)) (hv : v ∈ Ioo (0:ℝ) (d*r))
    (hu : Curve.UpperAt S N Ω (planeNet P) (retain (F ∩ G) v)) (hε : 0 ≤ ε)
    (he : ∀ᶠ n in atTop, Curve.reading S (N n) (retain (F ∩ G) v)
      ((F \ G) ∪ (G \ F)) ((F ∩ G) \ retain (F ∩ G) v) ≤ ε) :
    amount Ω (planeNet P) (F ∩ G) F G ≠ ⊤ ∧
      |(amount Ω (planeNet P) (F ∩ G) F G).toReal - measured Ω (planeNet P) F G v| ≤ ε := by
  have ho := hf.inter hg
  have ha : F \ closure G ⊆ F \ G := sdiff_subset_sdiff_right subset_closure
  have ht : G \ closure F ⊆ G \ F := sdiff_subset_sdiff_right subset_closure
  have hA : IsOpen (F \ closure G) := hf.sdiff isClosed_closure
  have hT : IsOpen (G \ closure F) := hg.sdiff isClosed_closure
  have h₁ := gain h hN hs hΩ hm (hc 1 one_pos) ho g.base g.first g.last
    (disjoint_union_left.mpr ⟨g.left,g.right⟩) hA hT ha ht hu he
  obtain ⟨hn,hval⟩ := sliced h hΩ hm hc hl hf hf' hg hg' hfg hgf g hv
  have h₂ := retain_sub (F ∩ G) v
  have h₃ : Price.slit (F ∩ G) v ⊆ F ∩ G := inter_subset_left
  rw [← hval]
  unfold amount Curve.charge
  rw [rejoin hl hr hm.isotone ho g.base.bounded v]
  exact error hΩ
    (hm.matrix _ (retain_open ho v) (g.base.bounded.subset h₂))
    (hm.matrix _ (slit_open ho v) (g.base.bounded.subset h₃))
    (hm.matrix _ hA (g.first.bounded.subset ha)) (hm.matrix _ hT (g.last.bounded.subset ht))
    (hm.locality (disjoint_sdiff_self_right.mono_right (inner_sub ..)))
    (hm.locality (g.left.symm.mono h₂ ha)) (hm.locality (g.right.symm.mono h₂ ht))
    (hm.locality (g.left.mono ha h₃)) (hm.locality (g.right.mono ht h₃))
    (hm.locality (g.apart.mono ha ht)) hn hε h₁

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Physical
