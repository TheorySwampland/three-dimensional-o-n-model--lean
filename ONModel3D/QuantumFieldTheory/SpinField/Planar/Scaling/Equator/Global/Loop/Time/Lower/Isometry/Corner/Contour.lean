module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Corner.Tube
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Isometry.Corner.Mean
import Mathlib.Tactic

/-! Integrate the two axial charts along complementary arcs of the corner disc. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Corner

open Metric Set

def disk (F : Triple → ℂ) (a b r : ℝ) (s ζ : ℂ) : ℂ :=
  F (z a r ζ,w b r ζ,s*P a b ζ)

def contour (F G : Triple → ℂ) (a b r θ : ℝ) (s : ℂ) : ℂ :=
  arcMean (disk F a b r s) (-θ) θ + arcMean (disk G a b r s) θ (2*Real.pi-θ)

private theorem disk_joint {F : Triple → ℂ} {a b r : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hF : Continuous F) :
    ContinuousOn (Function.uncurry (disk F a b r)) (univ ×ˢ closedBall 0 1) := by
  have hz : Continuous (z a r) := by unfold z; fun_prop
  have hw : Continuous (w b r) := by unfold w; fun_prop
  have hp : ContinuousOn (fun q : ℂ × ℂ => P a b q.2) (univ ×ˢ closedBall 0 1) :=
    (continuousOn_P ha hb).comp continuous_snd.continuousOn (fun _ h => h.2)
  exact hF.comp_continuousOn ((hz.comp continuous_snd).continuousOn.prodMk
    ((hw.comp continuous_snd).continuousOn.prodMk (continuous_fst.continuousOn.mul hp)))

private theorem disk_continuousOn {F : Triple → ℂ} {a b r : ℝ} {s : ℂ}
    (ha : 0 < a) (hb : 0 < b) (hF : Continuous F) :
    ContinuousOn (disk F a b r s) (closedBall 0 1) :=
  (disk_joint ha hb hF).comp (continuous_const.prodMk continuous_id).continuousOn
    fun _ h => ⟨mem_univ _,h⟩

private theorem disk_differentiableOn {F : Triple → ℂ} {a b r : ℝ} {s : ℂ}
    (ha : 0 < a) (hb : 0 < b) (hF : Differentiable ℂ F) :
    DifferentiableOn ℂ (disk F a b r s) (ball 0 1) := by
  have hz : Differentiable ℂ (z a r) := by unfold z; fun_prop
  have hw : Differentiable ℂ (w b r) := by unfold w; fun_prop
  exact hF.comp_differentiableOn (hz.differentiableOn.prodMk
    (hw.differentiableOn.prodMk ((differentiableOn_P ha hb).const_mul s)))

private theorem disk_entire {F : Triple → ℂ} {a b r : ℝ} (hF : Differentiable ℂ F) (ζ : ℂ) :
    Differentiable ℂ (fun s => disk F a b r s ζ) :=
  hF.comp ((differentiable_const (z a r ζ)).prodMk
    ((differentiable_const (w b r ζ)).prodMk (differentiable_id.mul_const (P a b ζ))))

theorem contour_entire {F G : Triple → ℂ} {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hF : Differentiable ℂ F) (hG : Differentiable ℂ G) (r θ : ℝ) :
    Differentiable ℂ (contour F G a b r θ) :=
  (arcMean_entire (disk_joint ha hb hF.continuous) (fun ζ _ => disk_entire hF ζ) (-θ) θ).add
    (arcMean_entire (disk_joint ha hb hG.continuous) (fun ζ _ => disk_entire hG ζ) θ (2*Real.pi-θ))

theorem contour_bound {F G : Triple → ℂ} {a b r θ : ℝ} {s : ℂ} (ht : 0 < θ)
    (ht' : θ < Real.pi)
    (hF : ∀ t ∈ Icc (-θ) θ, ‖disk F a b r s (circle t)‖ ≤ 1)
    (hG : ∀ t ∈ Icc θ (2*Real.pi-θ), ‖disk G a b r s (circle t)‖ ≤ 1) :
    ‖contour F G a b r θ s‖ ≤ 1 := by
  have h₁ := arcMean_bound (by linarith only [ht] : -θ ≤ θ) zero_le_one hF
  have h₂ := arcMean_bound (by linarith only [ht'] : θ ≤ 2*Real.pi-θ) zero_le_one hG
  calc
    _ ≤ ‖arcMean (disk F a b r s) (-θ) θ‖ +
          ‖arcMean (disk G a b r s) θ (2*Real.pi-θ)‖ := norm_add_le _ _
    _ ≤ (θ-(-θ))/(2*Real.pi)*1 + (2*Real.pi-θ-θ)/(2*Real.pi)*1 := add_le_add h₁ h₂
    _ = 1 := by field_simp [Real.pi_ne_zero]; ring

theorem contour_center {a b θ ρ : ℝ} (ha : 0 < a) (hb : 0 < b) (ht : 0 < θ)
    (ht' : θ < Real.pi) (hρ : 0 < ρ) (hρ' : ρ < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ (F G : Triple → ℂ) (r : ℝ) (s : ℂ) (B : ℝ),
      Differentiable ℂ F → Differentiable ℂ G → 0 ≤ B →
      (∀ ζ : ℂ, ‖ζ‖ ≤ ρ → ‖disk F a b r s ζ - disk G a b r s ζ‖ ≤ B) →
      (∀ x ∈ Icc ρ 1, ∀ t ∈ ({-θ,θ}:Set ℝ),
        ‖disk F a b r s ((x:ℂ)*circle t)-disk G a b r s ((x:ℂ)*circle t)‖ ≤ B) →
      ‖contour F G a b r θ s - G (a,b,s)‖ ≤ C*B := by
  obtain ⟨C,hC,hseam⟩ := seam ht ht' hρ hρ'
  refine ⟨C,hC,?_⟩
  intro F G r s B hF hG hB hsmall hsides
  have hcF := disk_continuousOn (r := r) (s := s) ha hb hF.continuous
  have hcG := disk_continuousOn (r := r) (s := s) ha hb hG.continuous
  have hdF := disk_differentiableOn (r := r) (s := s) ha hb hF
  have hdG := disk_differentiableOn (r := r) (s := s) ha hb hG
  have hcenter : arcMean (disk G a b r s) (-θ) θ +
      arcMean (disk G a b r s) θ (2*Real.pi-θ) = G (a,b,s) := by
    rw [arcMean_add hcG hdG θ]
    simp [disk,z,w,P_zero ha]
  have heq : contour F G a b r θ s - G (a,b,s) =
      arcMean (fun ζ => disk F a b r s ζ - disk G a b r s ζ) (-θ) θ := by
    rw [contour,← hcenter,arcMean_sub hcF hcG]
    abel
  rw [heq]
  exact hseam _ B hB (hcF.sub hcG) (hdF.sub hdG) hsmall hsides

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Corner
end
