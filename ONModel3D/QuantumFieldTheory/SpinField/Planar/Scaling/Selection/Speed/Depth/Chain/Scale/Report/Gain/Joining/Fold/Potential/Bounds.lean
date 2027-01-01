module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Evolution

/-! Uniform moment and reverse test bounds on the unit ball of background parameters. -/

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

variable
    (b : Actual.Jet.Series l R β hc hκ hq hh D hN hs u w₀ r₀ Y F)
    (e : Evolution l R β hc hκ hq hh D hN hs u w r ξ Y F V T)


namespace Evolution

include b e

theorem forward (n k : ℕ) (hk : 2 ≤ k) :
    ∃ d > (0:ℝ), ∀ γ > (0:ℝ), ∃ C > (0:ℝ), ∀ᶠ s in l,
      ∀ x, ‖x‖ ≤ 1 → ∀ i ≤ 2*R s,
        Source.Bound (q s i) k d (C*discount γ (i-R s)) (V s x n i) := by
  cases n with
  | zero =>
    obtain ⟨d,hd,h⟩ := (b.stage 0).forward b.built k hk
    refine ⟨d,hd,fun γ hγ => ?_⟩
    obtain ⟨C,hC,h⟩ := h γ hγ _ (factor_pos (u 0) ξ)
    refine ⟨C,hC,h.mono fun s h x _ => ?_⟩
    rw [((e.built s).initial x).1]
    exact h ξ le_rfl
  | succ n =>
    obtain ⟨d,hd,h⟩ := Positive.forward (e.stage n) e.built k hk
    refine ⟨d,hd,fun γ hγ => ?_⟩
    obtain ⟨C,hC,h⟩ := h γ hγ _ (maximum_pos (u n))
    exact ⟨C,hC,h.mono fun _ h x hx => h x (factor_le _ _ hx)⟩

theorem backward (n : ℕ) :
    ∃ j t : ℕ, 2 ≤ j ∧ ∀ γ > (0:ℝ), ∃ C > (0:ℝ), ∀ᶠ s in l,
      ∀ x, ‖x‖ ≤ 1 → ∀ i ≤ 2*R s,
        Reverse.Cost (q s i) j t (C*discount γ (i-R s)) (T s x n i) := by
  cases n with
  | zero =>
    obtain ⟨j,t,hj,h⟩ := (b.stage 0).backward b.built
    refine ⟨j,t,hj,fun γ hγ => ?_⟩
    obtain ⟨C,hC,h⟩ := h γ hγ _ (factor_pos (u 0) ξ)
    refine ⟨C,hC,h.mono fun s h x _ => ?_⟩
    rw [((e.built s).initial x).2]
    exact h ξ le_rfl
  | succ n =>
    obtain ⟨j,t,hj,h⟩ := Positive.backward (e.stage n) e.built
    refine ⟨j,t,hj,fun γ hγ => ?_⟩
    obtain ⟨C,hC,h⟩ := h γ hγ _ (maximum_pos (u n))
    exact ⟨C,hC,h.mono fun _ h x hx => h x (factor_le _ _ hx)⟩

end Evolution

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential
end
