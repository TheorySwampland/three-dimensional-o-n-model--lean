module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Bounds

/-! The reference centered equation at every order and its exact reverse forcing. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential

open Filter Finset MeasureTheory NonGaussian Reference
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Selection.Speed.Depth.Radial.Magnetic.Actual
open Actual.Update (Layers central vary)
open Chain.Scale.Report.Gain.Carrier (Decays)
open scoped Classical

open Meet.Green (discount discount_pos)
open Meet.Reading (positive Hilbert)
open Recovery.Letter.Restart.Symmetry (Group3)
open Chain.Scale.Report.Gain.Carrier (advance)
open Chain.Scale.Report.Gain.Carrier.Feedback (summed)
open Actual.Jet (Fields Laws Solvers Engine Stage Tame input following layers factor_pos maximum maximum_pos factor_le)
open Word.Arm (Sampling)
open Real (exp)
open scoped RealInnerProductSpace Topology

variable {A X : Type} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [NormedAddCommGroup X] [NormedSpace ℝ X] {N m n k : ℕ}
    {K : Channel (width m) A} {κ r r₀ : ℝ}
    {β : Group3 →* Equiv.Perm A} {hc : Meet.Mixing.Interior K} {hκ : 0 < κ}
    {D : Detector A X} {hN : D.sites ⊆ box N} {u : ∀ n, Sampling X (n+1)}
    {q : ℕ → ℕ → Letters A} {hq : ∀ s i, Lower (q s i) κ} {hh : ∀ s i, Homogeneous (q s i)}
    {l : Filter ℕ} {R S : ℕ → ℕ} {hs : ∀ s, N ≤ S s}
    {Y V : Fields X q} {F T : Laws A X S} {w₀ w : Solvers q S X} {ξ : X}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {η : ℝ}

set_option maxHeartbeats 900000

variable [FiniteDimensional ℝ X]
    (b : Actual.Jet.Series l R β hc hκ hq hh D hN hs u w₀ r₀ Y F)
    (e : Evolution l R β hc hκ hq hh D hN hs u w r ξ Y F V T)


namespace Evolution

include b e

theorem error (n k : ℕ) (hk : 2 ≤ k) :
    ∃ d > (0:ℝ), ∃ c > (0:ℝ), ∃ C > (0:ℝ), ∀ᶠ s in l,
      ∀ x, ‖x‖ ≤ 1 → ∀ i < 2*R s, R s ≤ 2*i →
      ∀ ht : K.push (q s i) = q s (i+1),
      Source.Bound (q s (i+1)) k d (C*exp (-(c*R s)))
        (V s x n (i+1) - (advance (hh s i) (positive (hq s i) hκ) ht (V s x n i) +
          summed (q s (i+1)) (source hc hκ (hq s) (Y s x) (F s x) (V s x) (T s x) n i).1)) := by
  cases n with
  | zero =>
    obtain ⟨d,hd,c,hc',h⟩ := (b.stage 0).error b.built b.rate k hk
    obtain ⟨C,hC,h⟩ := h _ (factor_pos (u 0) ξ)
    refine ⟨d,hd,c,hc',C,hC,h.mono fun s h x _ i hi hi' ht => ?_⟩
    rw [((e.built s).initial x).1,source_zero]
    simpa only [Actual.Jet.source_zero] using h ξ le_rfl i hi hi' ht
  | succ n =>
    obtain ⟨d,hd,c,hc',h⟩ := Positive.error (e.stage n) e.built b.built e.rate k hk
    obtain ⟨C,hC,h⟩ := h _ (maximum_pos (u n))
    exact ⟨d,hd,c,hc',C,hC,h.mono fun _ h x hx => h x (factor_le _ _ hx)⟩

theorem equations (n : ℕ) :
    ∀ᶠ s in l, ∀ x,
      (∀ i ≤ 2*R s, Update.Invariant β (layers hκ (hq s) (V s x) n i) ∧
        Physical.Centered (V s x n i)) ∧
      (∀ i < 2*R s, Interior.defect hc hκ (hq s) (T s x n) (layers hκ (hq s) (V s x) n) i =
        (source hc hκ (hq s) (Y s x) (F s x) (V s x) (T s x) n i).2) ∧
      Reverse.center D hN (hs s) (T s x n (R s)) = if n = 0 then ξ else 0 := by
  cases n with
  | zero =>
    filter_upwards [(b.stage 0).equations b.built] with s h x
    have hv : layers hκ (hq s) (V s x) 0 = layers hκ (hq s) (Y s ξ) 0 := by
      funext i
      rw [layers,layers,((e.built s).initial x).1]
    simpa only [hv,((e.built s).initial x).1,((e.built s).initial x).2,
      source_zero,Actual.Jet.source_zero] using h ξ
  | succ n =>
    simpa only [Nat.succ_ne_zero,ite_false] using
      Positive.equations (e.stage n) e.built b.built

end Evolution

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential
end
