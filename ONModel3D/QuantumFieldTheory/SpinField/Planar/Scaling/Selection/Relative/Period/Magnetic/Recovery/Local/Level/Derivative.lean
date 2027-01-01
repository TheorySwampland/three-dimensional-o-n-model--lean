module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Local.Level.Direct
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Local.Total.Partition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Full.Derivative


/-! The uncompressed letter response is exactly the derivative at the constant finite iterate. The narrower layout supplies all child-domain bounds. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Local.Level

open Network Network.Flow Finset
open Flow.Slot (Mass)
open Placement (Layout)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Report (Step)
open _root_.QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Letter
open Restart.Symmetry (Signed)
open Restart.Symmetry (Group3 site)
open scoped Classical

variable {κ A Θ : Type} [Fintype A] [Fintype Θ]
    {F : Network.Flow.Frame κ} {q u v s Δ σ : ℝ} {m k n : ℕ}
    {S : Step F u Δ σ m A Θ} {K : Reference.Channel (width m) A}
    {ρ : Group3 →* Equiv.Perm A}

open Report (vacuum)
open Critical (Spacing)
open UniqueCFT.Rigidity.Arc (Jet)

variable (η : Wide) (hA : 1 ≤ F.protect) (hq : q < 1/2) (hu : u < 1/2)
    (L : Layout F u u k)
    {a : Spacing} (h : Margin F q v u s a) (hs : ∀ i, s ≤ (L.scale i).val)
    (V : Values n (Mass F q)) (Y : A → Mass F q)

open UniqueCFT.Rigidity.Arc (QuotientRing RealJet)
open MvPowerSeries

variable {ι : Type} [Fintype ι] [DecidableEq ι] {M : ℕ} {Z : ι → MvPowerSeries ι ℝ}
    (hn : n ≤ M) (ψ : QuotientRing ι Z M →ₐ[ℝ] RealJet n)
    (S : Step F u Δ σ m A Θ) (K : Reference.Channel (width m) A)

theorem derivative (U : A → Mass F u) (D : Values n (A → Mass F u)) :
    Full.derivative S K hn ψ (fun _ => U) D =
      direct S.η S.protect S.region.small (Full.layout S) (Full.probability K) U D := by
  funext j c
  have he := Full.derivative_letter S K hn ψ (U := fun _ => U) analyticAt_const D c
  have hu := congrFun he j
  simp only [expand_const,Finset.sum_apply,Pi.smul_apply] at hu
  refine Eq.trans hu ?_
  refine Finset.sum_congr rfl fun t _ => congrArg (_ • ·) ?_
  exact Finset.sum_congr rfl fun i _ =>
    (congrFun (leaf_eq S.η S.protect S.region.small (Full.layout S) U D t i) j).symm

theorem tight {b : ℝ} (hr : Report.Region S.grading u q S.r b) (hq : q ≤ v) (hv : v ≤ u) :
    Total.Fits (Full.layout S) v := by
  intro i
  have he := (narrow S hr).inside i
  exact (add_le_add le_rfl (mul_le_mul_of_nonneg_left hv
    ((Full.layout S).scale i).property.le)).trans (he.trans hq)

theorem sizes (i : Full.Child m S.r) :
    (Full.layout S).scale i = Bump.mesh m :=
  Initial.Step.layout_scale S _ _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Local.Level
end
