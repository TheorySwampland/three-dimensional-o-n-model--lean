module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Chain.Variation.Valid
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Transfer.Schedule

/-!
# The central bound for a mixed-mesh survey

The physical origin is the inserted mark. The ordinary fields, their
individual velocities and their ordered accelerations coincide exactly
with those in the finite Gaussian survey.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root.Nets

open Critical NonGaussian QFTInfra.Foundation
open Chain.Variation Chain.Report

variable (N : Nets) (W : Grid.Window) (ν : Grid.Law) (r : ℕ) (ω : Sample)
    (k : Label) (S : Finset Label)

def surveyPlan : Plan where
  law := ν
  window := W
  k := N.k
  spacing := N.length k.1
  origin := N.point ω k
  cutoff := r

def surveyLayout : Layout ↥S where
  template _ := none
  entry u := {
    length := N.length u.1.val.1
    frame := ω.1
    height := N.height ω u.1
    pos := (N.length k.1)⁻¹ • (N.point ω u.1 - N.point ω k)
    color := u.2
  }
  length u := N.length_pos u.1.val.1

theorem survey_center (u : ↥S × Fin 2) :
    (N.surveyPlan W ν r ω k).center ((N.surveyLayout ω k S).entry u) = N.point ω u.1 := by
  simp only [Plan.center, surveyPlan, surveyLayout, smul_inv_smul₀ (N.length_pos k.1).ne']
  abel

theorem survey_realizes (j : ↥S) :
    (N.surveyLayout ω k S).Realizes (N.surveyPlan W ν r ω k)
      (N.surveyAcceleration W ν r ω k S j) where
  signal u := by
    change (N.surveyPlan W ν r ω k).signal ((N.surveyLayout ω k S).entry u) = _
    rw [Plan.signal, survey_center]
    rfl
  first u a := by
    change (N.surveyPlan W ν r ω k).first ((N.surveyLayout ω k S).entry u) a = _
    rw [Plan.first, survey_center, Chain.Flow.full, survey_drive]
    rfl
  second u a b := by
    change (N.surveyPlan W ν r ω k).second ((N.surveyLayout ω k S).entry u) a b = _
    rw [Plan.second, survey_center]
    rfl

variable {ν r ω k S} {D : ℝ} {L : ℕ}

theorem survey_ready (hr : 6 * N.reach ≤ r) (ha : N.anchor ω k = 0)
    (h : Schedule ν W N.k (N.length k.1) D L) (hv : ModestAt W N.k L)
    (hd : N.depth k.1 ≤ Real.exp (L : ℝ)) :
    (N.surveyPlan W ν r ω k).Ready D (N.depth k.1) L := by
  refine ⟨h, hv, N.depth_one k.1, hd, ?_, ?_⟩
  · have hp := N.point_anchor ω k
    rw [ha, map_zero, sub_zero] at hp
    exact hp
  change 600 * (N.length k.1 * N.depth k.1) ≤ (r : ℝ)
  rw [depth, mul_div_cancel₀ _ (N.length_pos k.1).ne']
  have he : 102 * N.width ≤ (N.reach : ℝ) := Nat.le_ceil _
  have ht : 6 * (N.reach : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  linarith only [N.width_four, he, ht]

theorem survey_fits (hc : N.Comparable) (hs : S ⊆ N.enlarged ω k)
    (ν : Grid.Law) (r : ℕ) (j : ↥S) :
    (N.surveyLayout ω k S).Fits (N.surveyPlan W ν r ω k) (N.depth k.1) 0 := by
  intro u
  refine ⟨hc k.1 u.1.val.1, hc u.1.val.1 k.1, N.height_le _ _, ?_⟩
  have ht := N.survey_radius W ν r (hs.trans (N.patch_subset ω k)) j u.1
  rw [Nat.cast_zero, mul_zero, add_zero]
  exact ht

theorem survey_central (hc : N.Comparable) (hr : 6 * N.reach ≤ r)
    (ha : N.anchor ω k = 0) (hs : S ⊆ N.enlarged ω k) (j : ↥S)
    (h : Schedule ν W N.k (N.length k.1) D L) (hv : ModestAt W N.k L)
    (hd : N.depth k.1 ≤ Real.exp (L : ℝ))
    (hm : (Fintype.card (↥S × Fin 2) : ℝ) ≤ (L : ℝ)) :
    Chain.Central (N.surveyAcceleration W ν r ω k S j) ν L :=
  (N.survey_realizes W ν r ω k S j).central (Layout.admissible
    (N.survey_ready W hr ha h hv hd) (N.survey_fits W hc hs ν r j) (fun _ => rfl) hm)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root.Nets
end
