module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Center.Scalar
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Center.Projection

/-! The centered representative retains symmetry, the initial physical column and every prescribed spatial moment. -/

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

namespace Center

variable (b : Actual.Jet.Series l R β hc hκ hq hh D hN hs u w₀ r₀ Y F)
    (h : Column l R β hc hκ hq hh D hN hs ξ Y F V T)


include h in
theorem initial :
    ∀ᶠ s in l, ∀ x, ∀ i ≤ 2*R s,
      corrected hκ hq F V s x 0 i = Y s ξ 0 i := by
  filter_upwards [h.equations 0] with s he x i hi
  exact (first (positive (hq s i) hκ) (fun j => F s x j i) (V := fun j => V s x j i)
    ((he x).1 i hi).2).trans (congrFun (h.initial s x).1 i)

include h in
theorem symmetric (n : ℕ) :
    ∀ᶠ s in l, ∀ x, ∀ i ≤ 2*R s,
      Update.Invariant β (layers hκ (hq s) (corrected hκ hq F V s x) n i) := by
  filter_upwards [h.equations n] with s he x i hi
  exact invariant (positive (hq s i) hκ) (X := V s x n i) ((he x).1 i hi).1
    (scalar hκ hq F V s x n i)

include b h in
theorem spatial (n k : ℕ) (hk : 2 ≤ k) :
    ∃ d > (0:ℝ), ∀ γ > (0:ℝ), ∃ C > (0:ℝ), ∀ᶠ s in l,
      ∀ x, ‖x‖ ≤ 1 → ∀ i ≤ 2*R s, Source.Bound (q s i) k d (C*discount γ (i-R s))
        (corrected hκ hq F V s x n i) := by
  obtain ⟨d,hd,hv⟩ := h.forward n k hk
  refine ⟨d,hd,fun γ hγ => ?_⟩
  obtain ⟨C,hC,hv⟩ := hv γ hγ
  obtain ⟨B,hB,hb⟩ := scalar_bound b h n hγ
  refine ⟨C+B,add_pos hC hB,?_⟩
  filter_upwards [hv,hb] with s hv hb x hx i hi
  rw [corrected_eq,add_mul]
  exact (bound (hv x hx i hi) _ (by omega) hd).mono le_rfl le_rfl
    (add_le_add le_rfl (hb x hx i hi))

end Center

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential
end
