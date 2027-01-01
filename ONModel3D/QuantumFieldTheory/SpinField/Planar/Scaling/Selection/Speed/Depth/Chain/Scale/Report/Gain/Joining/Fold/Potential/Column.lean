module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Control

/-! A column at a fixed direction on the unchanged background. All constants are uniform on the background unit ball. -/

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


structure Column (l : Filter ℕ) (R : ℕ → ℕ) (β : Group3 →* Equiv.Perm A)
    (hc : Meet.Mixing.Interior K) (hκ : 0 < κ) (hq : ∀ s i, Lower (q s i) κ)
    (hh : ∀ s i, Homogeneous (q s i)) (D : Detector A X) (hN : D.sites ⊆ box N)
    (hs : ∀ s, N ≤ S s) (ξ : X)
    (Y : Fields X q) (F : Laws A X S) (V : Fields X q) (T : Laws A X S) : Prop where
  initial : ∀ s x, V s x 0 = Y s ξ 0 ∧ T s x 0 = F s ξ 0
  graded : ∀ s n i, Actual.Jet.Graded n (fun x => V s x n i) ∧ Actual.Jet.Graded n (fun x => T s x n i)
  forward : ∀ n k : ℕ, 2 ≤ k → ∃ d > (0:ℝ), ∀ γ > (0:ℝ), ∃ C > (0:ℝ), ∀ᶠ s in l,
    ∀ x, ‖x‖ ≤ 1 → ∀ i ≤ 2*R s,
      Source.Bound (q s i) k d (C*discount γ (i-R s)) (V s x n i)
  backward : ∀ n, ∃ j t : ℕ, 2 ≤ j ∧ ∀ γ > (0:ℝ), ∃ C > (0:ℝ), ∀ᶠ s in l,
    ∀ x, ‖x‖ ≤ 1 → ∀ i ≤ 2*R s,
      Reverse.Cost (q s i) j t (C*discount γ (i-R s)) (T s x n i)
  error : ∀ n k : ℕ, 2 ≤ k → ∃ d > (0:ℝ), ∃ c > (0:ℝ), ∃ C > (0:ℝ), ∀ᶠ s in l,
    ∀ x, ‖x‖ ≤ 1 → ∀ i < 2*R s, R s ≤ 2*i →
    ∀ ht : K.push (q s i) = q s (i+1),
    Source.Bound (q s (i+1)) k d (C*exp (-(c*R s)))
      (V s x n (i+1) - (advance (hh s i) (positive (hq s i) hκ) ht (V s x n i) +
        summed (q s (i+1)) (source hc hκ (hq s) (Y s x) (F s x) (V s x) (T s x) n i).1))
  equations : ∀ n, ∀ᶠ s in l, ∀ x,
    (∀ i ≤ 2*R s, Update.Invariant β (layers hκ (hq s) (V s x) n i) ∧
      Physical.Centered (V s x n i)) ∧
    (∀ i < 2*R s, Interior.defect hc hκ (hq s) (T s x n) (layers hκ (hq s) (V s x) n) i =
      (source hc hκ (hq s) (Y s x) (F s x) (V s x) (T s x) n i).2) ∧
    Reverse.center D hN (hs s) (T s x n (R s)) = if n = 0 then ξ else 0

theorem column [FiniteDimensional ℝ X]
    (b : Actual.Jet.Series l R β hc hκ hq hh D hN hs u w₀ r₀ Y F)
    (e : Engine l R β hc hκ hq hh D hN hs w r)
    (hr : Update.Ring.Physical ν η) (he : Screen ν η)
    (ht : ∀ᶠ s in l, ∀ i < 2*R s, Update.Ring.Step ν hc (q s i) (q s (i+1)) η)
    (hx : ‖ξ‖ ≤ 1) :
    ∃ V T, Column l R β hc hκ hq hh D hN hs ξ Y F V T := by
  obtain ⟨V,T,h⟩ := evolution b e hr he ht hx
  exact ⟨V,T,fun s => (h.built s).initial,
    fun s n i => ⟨(h.built s).potential_grade n i,(h.built s).row_grade n i⟩,
    h.forward b,h.backward b,h.error b,h.equations b⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential
end
