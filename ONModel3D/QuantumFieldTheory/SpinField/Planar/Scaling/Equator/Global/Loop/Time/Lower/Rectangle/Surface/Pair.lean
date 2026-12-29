module

public import UniqueCFT.Conformal.Spectrum.Horizontal
import Mathlib.Tactic.Choose

/-! Local commutation of two generated plane nets extends to open regions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Surface

open Set Metric
open UniqueCFT.Entropy.PulseWord.Algebra
open UniqueCFT.GNS.Spectrum.Completion (Generated)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- A finite cover of a compact neighborhood in the second region gives a single
neighborhood of each point of the first region that commutes with its algebra. -/
theorem pair_extend {M N : Set ℂ → VonNeumannAlgebra H}
    (hM : Generated M) (hN : Generated N) {D E : Set ℂ} (hD : IsOpen D) (hE : IsOpen E)
    (h : ∀ x ∈ D, ∀ y ∈ E, ∃ U V : Set ℂ,
      IsOpen U ∧ x ∈ U ∧ IsOpen V ∧ y ∈ V ∧ Apart (M U) (N V)) :
    Apart (M D) (N E) := by
  classical
  apply Apart.symm
  change N E ≤ (M D).commutant
  apply hN.generate _ _ hE
  intro y hy
  obtain ⟨δ,hδ,hball⟩ := Metric.isOpen_iff.mp hE y hy
  let E' := ball y (δ/2)
  let K := closedBall y (δ/2)
  have hKE : K ⊆ E := (closedBall_subset_ball (half_lt_self hδ)).trans hball
  have hLeft : Apart (M D) (N E') := by
    change M D ≤ (N E').commutant
    apply hM.generate _ _ hD
    intro x hx
    have hLocal : ∀ z ∈ K, ∃ U V : Set ℂ,
        IsOpen U ∧ x ∈ U ∧ IsOpen V ∧ z ∈ V ∧ Apart (M U) (N V) :=
      fun z hz => h x hx z (hKE hz)
    choose! U V hU hxU hV hzV hApart using hLocal
    obtain ⟨S,hSK,hCov⟩ := (isCompact_closedBall y (δ/2)).elim_nhds_subcover V
      (fun z hz => (hV z hz).mem_nhds (hzV z hz))
    let U₀ := ⋂ z ∈ S, U z
    have hU₀ : IsOpen U₀ := isOpen_biInter_finset fun z hz => hU z (hSK z hz)
    have hx₀ : x ∈ U₀ := by
      simp only [U₀,mem_iInter]
      exact fun z hz => hxU z (hSK z hz)
    have hPair : Apart (N E') (M U₀) := by
      change N E' ≤ (M U₀).commutant
      apply hN.generate _ _ isOpen_ball
      intro w hw
      obtain ⟨z,hz,hwz⟩ := mem_iUnion₂.mp (hCov (ball_subset_closedBall hw))
      have hSub : U₀ ⊆ U z := by
        intro u hu
        simp only [U₀,mem_iInter] at hu
        exact hu z hz
      exact ⟨V z ∩ E', (hV z (hSK z hz)).inter isOpen_ball, ⟨hwz,hw⟩,
        (hApart z (hSK z hz)).symm.mono (hN.mono inter_subset_left) (hM.mono hSub)⟩
    exact ⟨U₀,hU₀,hx₀,hPair.symm⟩
  exact ⟨E',isOpen_ball,mem_ball_self (half_pos hδ),hLeft.symm⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Surface
end
