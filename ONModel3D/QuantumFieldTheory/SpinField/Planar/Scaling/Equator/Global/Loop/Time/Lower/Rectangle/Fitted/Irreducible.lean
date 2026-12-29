module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Contact.Fitted.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Decay
public import UniqueCFT.Conformal.Notch.Reserve
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Contact.Split.Window
import Mathlib.Tactic.NormNum

/-! The two covariance patches share a finite volume. Their digit
sets therefore meet the fitting condition for localization. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower

open Filter Set Metric MeasureTheory StatisticalMechanics
open UniqueCFT.Modular.Inclusion UniqueCFT.Entropy UniqueCFT.Entropy.Pulse UniqueCFT.Entropy.Sweep
open Light (Index Patch)
open NonGaussian (betaChi)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {G : Ground H} {t : ℕ → ℝ} {U : Ultrafilter ℕ} {V : Ultrafilter Index}
  {ν : ProbabilityMeasure (SpinConfiguration 2)}

theorem FittedLocalization.irreducible (h : FittedLocalization G.vacuum (planeNet G.net) t V)
    (hν : IsFreeBoundaryState betaChi ν) (hV : (V : Filter Index) ≤ Light.mesh U)
    (ht : Tendsto t U atTop) (ho : Notch.Outer (planeNet G.net)) :
    ∀ a ∈ (planeNet G.net univ).commutant, ∃ c : ℂ, a = c • (1 : H →L[ℂ] H) := by
  let ω : ℕ → Circle × ℂ := fun _ => (1,0)
  have hω : ∀ i, (ω i).2 ∈ cell := by simp [ω,mem_cell]
  obtain ⟨W,hW,hlocal⟩ := h ω hω
  apply Splitting.irreducible_of_localized h.unit
    (Notch.plane_cyclic G univ isOpen_univ univ_nonempty) ho hV
  intro ε hε
  obtain ⟨L,_,hFit,hRemove,hbound⟩ := Decay.window_covariance hν ht hω hV hε
  let A := ball (0 : ℂ) (1/2)
  let B := ball (L : ℂ) (1/2)
  let P := Contact.test t ω (ball (0 : ℂ) 1)
  let Q := Contact.test t ω (ball (L : ℂ) 1)
  have hBits : ∀ᶠ p : Index in V, P.bits p ∪ (P.remove Q).bits p ⊆ Patch.total p :=
    hFit.mono fun _ hp => P.fits Q hp
  have hr : 0 < (1/2 : ℝ) := by norm_num
  refine ⟨A,B,P,Q,W,isOpen_ball,nonempty_ball.mpr hr,isOpen_ball,nonempty_ball.mpr hr,
    hFit,hW,?_,?_,hbound⟩
  · exact hlocal isOpen_ball (window_ball _ _) P
      (hBits.mono fun _ hp => Finset.subset_union_left.trans hp) (Splitting.half_margin hV 0)
  · obtain ⟨δ,hδ,hmargin⟩ := Splitting.half_margin (t := t) (ω := ω) hV (L : ℂ)
    refine hlocal isOpen_ball (window_ball _ _) (P.remove Q)
      (hBits.mono fun _ hp => Finset.subset_union_right.trans hp) ⟨δ,hδ,?_⟩
    filter_upwards [hmargin,hRemove] with p hp he a ha b hb
    rw [he]
    exact hp a ha b hb

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower
end
