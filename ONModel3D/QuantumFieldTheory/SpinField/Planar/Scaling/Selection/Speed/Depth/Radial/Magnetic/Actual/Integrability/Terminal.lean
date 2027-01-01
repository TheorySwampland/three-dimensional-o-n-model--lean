module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Jet.Series

/-! The exact right boundary and adjoint equations hold
simultaneously for every input direction. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Integrability

open Jet (Series Fields Laws Solvers forcing input following)
open Filter Finset Reference NonGaussian
open Meet.Green (discount discount_pos discount_near)
open Meet.Reading (positive Hilbert)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Recovery.Letter.Restart.Symmetry (Group3)
open Chain.Scale.Report.Gain.Carrier (Decays advance)
open Chain.Scale.Report.Gain.Carrier.Tier (Symmetric Respects zero_decays)
open Chain.Scale.Report.Gain.Carrier.Spin (Admissible)
open Chain.Scale.Report.Gain.Carrier.Feedback (summed)
open Word.Arm (Sampling)
open Real (exp)
open scoped Classical RealInnerProductSpace

variable {A X : Type} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [NormedAddCommGroup X] [NormedSpace ℝ X] {s m N n k j p t : ℕ}
    {K : Channel (width m) A} {κ γ d r B e C₁ C₂ C₃ : ℝ}
    {β : Group3 →* Equiv.Perm A} {hc : Meet.Mixing.Interior K} {hκ : 0 < κ}
    {D : Detector A X} {hN : D.sites ⊆ box N} {u : ∀ n, Sampling X (n+1)}
    {q : ℕ → ℕ → Letters A} {hq : ∀ s i, Lower (q s i) κ} {hh : ∀ s i, Homogeneous (q s i)}
    {l : Filter ℕ} {R S : ℕ → ℕ} {hs : ∀ s, N ≤ S s}
    {Y : Fields X q} {F : Laws A X S} {w : Solvers q S X}
    {ν : MeasureTheory.ProbabilityMeasure (SpinConfiguration 2)} {η : ℝ}


theorem terminal (h : Series l R β hc hκ hq hh D hN hs u w r Y F) (n : ℕ) :
    ∀ᶠ s in l, ∀ x, F s x n (2*R s) = 0 ∧ ∀ i < 2*R s,
      Interior.defect hc hκ (hq s) (F s x n) (Jet.layers hκ (hq s) (Y s x) n) i =
        (forcing hκ hq hc Y F n s x i).2 := by
  obtain ⟨j,t,_,g⟩ := h.stage n
  obtain ⟨d,_,e,_,g⟩ := g 2 le_rfl
  obtain ⟨γ,_,B,_,C₁,_,C₂,_,C₃,_,g⟩ := g 1 one_pos
  filter_upwards [g] with s gs x
  obtain ⟨ht,hw⟩ := gs
  refine ⟨?_,Jet.Local.step (ht := ht) hw (h.built s) x⟩
  have hz (i : Fin (u n).n) :
      (Jet.applyAt hc hκ (hq s) u (w s) (Y s) (F s) n i).2 (2*R s) = 0 :=
    (hw _ ((u n).small i)).1.1.terminal
  rw [(h.built s n x (2*R s)).2]
  simp only [Jet.assemble,hz,smul_zero,sum_const_zero]

theorem normalized (h : Series l R β hc hκ hq hh D hN hs u w r Y F) (n : ℕ) :
    ∀ᶠ s in l, ∀ x, ‖x‖ ≤ 1 → ∀ i ≤ 2*R s, F s x n i 1 = 0 := by
  obtain ⟨j,t,_,g⟩ := (h.stage n).backward h.built
  obtain ⟨C,_,g⟩ := g 1 one_pos (Jet.maximum (u n)) (Jet.maximum_pos _)
  filter_upwards [g] with s gs x hx i hi
  exact (gs x (Jet.factor_le _ _ hx) i hi).1

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Integrability
end
