module

public import UniqueCFT.Entropy.Contact.Covariance
public import UniqueCFT.Entropy.Contact.Seam
public import UniqueCFT.Geometry.Pulse.LineBox
import Mathlib.Tactic.Linarith

/-! Finite matrix probes can be selected inside the two physical rectangles
and moved together by a vacuum-preserving translation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Rectangle

open Filter Set
open UniqueCFT.Entropy.Sweep UniqueCFT.Entropy.PulseWord.Algebra
open UniqueCFT.Geometry.Wedge (conjugate conjugate_mono)
open UniqueCFT.Geometry.Pulse (lineBox isOpen_lineBox isBounded_lineBox)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {Ω : H} {M : Set ℂ → VonNeumannAlgebra H} {D W v : ℝ}

/-- The value is witnessed by two finite matrix factors in the specified
physical rectangles. Both detectors can be retained when copies are joined. -/
def probes (Ω : H) (M : Set ℂ → VonNeumannAlgebra H) (D W v : ℝ) : Prop :=
  ∃ F G : VonNeumannAlgebra H, Factor F ∧ Factor G ∧
    F ≤ M (lineBox 0 (-D) W D) ∧ G ≤ M (lineBox 0 2 W D) ∧ v ≤ mutualInfo Ω F G

theorem parallel_disjoint (x y D W : ℝ) :
    Disjoint (lineBox x (-D) W D) (lineBox y 2 W D) := by
  refine Set.disjoint_left.mpr fun z hu hd => ?_
  linarith only [(show z.im < -D + D from hu.2.2.2),(show 2 < z.im from hd.2.2.1)]

theorem probes_of_lt (hΩ : ‖Ω‖ = 1) (hm : PlanarLocal M)
    (hf : FiniteInfo Ω (M (lineBox 0 (-D) W D)) (M (lineBox 0 2 W D)))
    (hv : v < mutualInfo Ω (M (lineBox 0 (-D) W D)) (M (lineBox 0 2 W D))) :
    probes Ω M D W v := by
  obtain ⟨F,hF⟩ := hm.matrix _ (isOpen_lineBox 0 (-D) W D) (isBounded_lineBox 0 (-D) W D)
  obtain ⟨G,hG⟩ := hm.matrix _ (isOpen_lineBox 0 2 W D) (isBounded_lineBox 0 2 W D)
  have ha := hm.locality (parallel_disjoint 0 0 D W)
  obtain ⟨i,hi⟩ := ((hf.tendsto_inner_left hΩ ha (hF.inner Ω)).eventually_const_lt hv).exists
  obtain ⟨j,hj⟩ := (((hG.inner Ω).mutual_tendsto hΩ (hF.factor i)
    (ha.mono (hF.subset i) le_rfl)).eventually_const_lt hi).exists
  exact ⟨F i,G j,hF.factor i,hG.factor j,hF.subset i,hG.subset j,hj.le⟩

private theorem translate_box (x y W D : ℝ) :
    (fun z : ℂ => z + ((-x : ℝ) : ℂ)) ⁻¹' lineBox 0 y W D = lineBox x y W D := by
  ext z
  simp only [mem_preimage, lineBox, mem_ofPred_eq, Complex.add_re, Complex.add_im,
    Complex.ofReal_re, Complex.ofReal_im, add_zero, zero_add]
  constructor <;> rintro ⟨h₁,h₂,h₃,h₄⟩ <;>
    exact ⟨by linarith only [h₁],by linarith only [h₂],h₃,h₄⟩

theorem probes_at (hΩ : ‖Ω‖ = 1) (hm : PlanarRigid Ω M) (h : probes Ω M D W v) (x : ℝ) :
    ∃ F G : VonNeumannAlgebra H, Factor F ∧ Factor G ∧
      F ≤ M (lineBox x (-D) W D) ∧ G ≤ M (lineBox x 2 W D) ∧ v ≤ mutualInfo Ω F G := by
  obtain ⟨F,G,hF,hG,hu,hl,hi⟩ := h
  obtain ⟨U,hU,hm⟩ := hm.translate (-x)
  have he (y : ℝ) : M (lineBox x y W D) = conjugate U (M (lineBox 0 y W D)) := by
    rw [← translate_box, hm _ (isOpen_lineBox 0 y W D) (isBounded_lineBox 0 y W D)]
  refine ⟨conjugate U F,conjugate U G,hF.conjugate U,hG.conjugate U,?_,?_,?_⟩
  · rw [he]
    exact conjugate_mono U hu
  · rw [he]
    exact conjugate_mono U hl
  simpa only [hU] using hi.trans_eq (mutualInfo_conjugate U hΩ F G).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Rectangle
end
