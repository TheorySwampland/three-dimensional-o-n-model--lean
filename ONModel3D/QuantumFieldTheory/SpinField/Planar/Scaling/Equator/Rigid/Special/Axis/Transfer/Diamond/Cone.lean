module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Transfer.Diamond
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin.Real
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Order
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Transfer.Diamond
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin.Sector
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-! A common timelike phase places the future test vectors in the polar of the past cone. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Transfer

open Critical QFTInfra.Foundation Set Complex MeasureTheory ClosedSubmodule
open Critical.Rotation (EnergyPoint)
open Margin (realWindows spectralLeg windows_subset_realWindows)
open Projection (Inside phaseFactor windows)
open Projection.Inversion (plane interval orderPhase ordered orderedKernel phase_cancel phase_norm)
open UniqueCFT.Diamond (minkowski)
open UniqueCFT.Modular
open scoped InnerProductSpace ComplexConjugate

def future (b : ℝ) : Set (Point 2) := {x | b + ‖plane x‖ < x 0}

theorem future_open (b : ℝ) : IsOpen (future b) :=
  isOpen_lt (continuous_const.add continuous_plane.norm) (continuous_apply 0)

theorem future_nonempty (b : ℝ) : (future b).Nonempty := by
  let x : Point 2 := ![b+1, 0, 0]
  have hz : plane x = 0 := by
    ext i
    fin_cases i <;> rfl
  refine ⟨x, ?_⟩
  change b + ‖plane x‖ < b+1
  rw [hz, norm_zero, add_zero]
  linarith

theorem past_future_phase (Δ : ℝ) {b : ℝ} {x y : Point 2}
    (hx : x ∈ past b) (hy : y ∈ future b) : phaseFactor Δ * orderPhase Δ x y = 1 := by
  change ‖plane x‖ < b-x 0 at hx
  change b + ‖plane y‖ < y 0 at hy
  have ht : x 0 < y 0 := by linarith only [hx, hy, norm_nonneg (plane x), norm_nonneg (plane y)]
  have hs : 0 < minkowski (x-y) (x-y) := by
    rw [interval, sub_pos]
    apply (sq_lt_sq₀ (norm_nonneg _) (abs_nonneg _)).mpr
    rw [Pi.sub_apply, abs_of_neg (sub_neg.mpr ht)]
    have he : ‖plane (x-y)‖ ≤ ‖plane x‖ + ‖plane y‖ := norm_sub_le (plane x) (plane y)
    linarith only [hx, hy, he]
  rw [orderPhase, ite_eq_left hs, ite_eq_left ht, phase_cancel]

private theorem separating_of_polar_cyclic {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] (K : ClosedSubmodule ℝ E)
    (hcyclic : K.symplComp ⊔ K.symplComp.mulI = ⊤) : K ⊓ K.mulI = ⊥ := by
  have he : K ≤ K.symplComp.symplComp := by rw [symplComp_symplComp_eq]
  have hi : K.mulI ≤ K.symplComp.mulI.symplComp := by
    rw [← mulI_symplComp]
    intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_mulI_iff.mp hy
    exact mulI_mem (he hx)
  apply bot_unique
  refine (inf_le_inf he hi).trans ?_
  rw [← symplComp_sup, hcyclic]
  intro y hy
  rw [mem_bot]
  have hh := mem_symplComp_iff.mp hy (I • y) (by trivial)
  simp only [inner_smul_left, Complex.conj_I, neg_mul, Complex.neg_im, Complex.I_mul_im,
    neg_eq_zero] at hh
  exact inner_self_eq_zero.mp (Complex.ext hh (inner_self_im (𝕜 := ℂ) y))

variable {σ : Measure EnergyPoint} {Δ C : ℝ}
    (hk : ∀ F H : RealTest, HasCompactSupport ⇑F → HasCompactSupport ⇑H →
      Integrable (ordered Δ C F H) ∧
        ⟪spectralLeg σ F, spectralLeg σ H⟫_ℂ = ∫ u, ordered Δ C F H u)

include hk

theorem phased_future_mem {D U : Set (Point 2)}
    (hclose : closure (windows (spectralLeg σ) D) = (realWindows σ D : Set (Lp ℂ 2 σ)))
    (hphase : ∀ x ∈ D, ∀ y ∈ U, phaseFactor Δ * orderPhase Δ x y = 1)
    {H : RealTest} (hH : Inside U H) :
    phaseFactor Δ • spectralLeg σ H ∈ (realWindows σ D).symplComp := by
  apply mem_symplComp_iff.mpr
  intro z hz
  change z ∈ (realWindows σ D : Set (Lp ℂ 2 σ)) at hz
  rw [← hclose] at hz
  have hclosed : IsClosed {w : Lp ℂ 2 σ | (⟪w, phaseFactor Δ • spectralLeg σ H⟫_ℂ).im = 0} :=
    isClosed_eq (by fun_prop) continuous_const
  refine closure_minimal ?_ hclosed hz
  rintro _ ⟨F, hF, rfl⟩
  obtain ⟨hi, he⟩ := hk F H hF.1 hH.1
  change (⟪spectralLeg σ F, phaseFactor Δ • spectralLeg σ H⟫_ℂ).im = 0
  rw [inner_smul_right, he, ← integral_const_mul]
  have hi' : Integrable (fun u => phaseFactor Δ * ordered Δ C F H u) := hi.const_mul _
  refine (integral_im hi').symm.trans ?_
  have hm (u : Point 2 × Point 2) : (phaseFactor Δ * ordered Δ C F H u).im = 0 := by
    by_cases hf : F u.1 = 0
    · simp [ordered, hf]
    by_cases hh : H u.2 = 0
    · simp [ordered, hh]
    have hu := hphase u.1 (hF.2 (subset_tsupport ⇑F hf)) u.2 (hH.2 (subset_tsupport ⇑H hh))
    let r := C * |minkowski (u.1-u.2) (u.1-u.2)| ^ (-Δ)
    change (phaseFactor Δ * ((F u.1 : ℂ) * ((H u.2 : ℂ) *
      (orderPhase Δ u.1 u.2 * (r : ℂ))))).im = 0
    rw [show phaseFactor Δ * ((F u.1 : ℂ) * ((H u.2 : ℂ) * (orderPhase Δ u.1 u.2 * (r : ℂ)))) =
      (F u.1 : ℂ) * ((H u.2 : ℂ) * ((phaseFactor Δ * orderPhase Δ u.1 u.2) * (r : ℂ))) by ring,
      hu, one_mul]
    simp [Complex.mul_im]
  change (∫ u, (phaseFactor Δ * ordered Δ C F H u).im) = 0
  simp only [hm, integral_zero]

theorem past_standard
    (hD : ∀ D : Set (Point 2), D.Nonempty → IsOpen D →
      Dense (Submodule.span ℂ (windows (spectralLeg σ) D) : Set (Lp ℂ 2 σ)))
    (hclose : ∀ D : Set (Point 2),
      closure (windows (spectralLeg σ) D) = (realWindows σ D : Set (Lp ℂ 2 σ)))
    (b : ℝ) : Standard (realWindows σ (past b)) := by
  let K := realWindows σ (past b)
  let P := windows (spectralLeg σ) (future b)
  let A := (fun z : Lp ℂ 2 σ => phaseFactor Δ • z) '' P
  have hA : A ⊆ K.symplComp := by
    rintro _ ⟨_, ⟨H,hH,rfl⟩, rfl⟩
    exact phased_future_mem hk (hclose (past b)) (fun _ hx _ hy => past_future_phase Δ hx hy) hH
  have hn : phaseFactor Δ ≠ 0 := fun h => by simpa [h] using phase_norm Δ
  have hspan : Submodule.span ℂ P ≤ Submodule.span ℂ A := by
    apply Submodule.span_le.mpr
    intro z hz
    change z ∈ Submodule.span ℂ A
    have hv : phaseFactor Δ • z ∈ Submodule.span ℂ A := Submodule.subset_span ⟨z,hz,rfl⟩
    simpa only [inv_smul_smul₀ hn] using (Submodule.span ℂ A).smul_mem (phaseFactor Δ)⁻¹ hv
  have hdense := (hD (future b) (future_nonempty b) (future_open b)).mono
    (show (Submodule.span ℂ P : Set (Lp ℂ 2 σ)) ⊆ Submodule.span ℂ A from hspan)
  have hcyclic := Margin.cyclic_of_dense_span K.symplComp hA hdense
  have hsep := separating_of_polar_cyclic K hcyclic
  exact ⟨⟨K, hsep, Margin.cyclic_of_dense_span K (windows_subset_realWindows σ _)
    (hD (past b) (past_nonempty b) (past_open b))⟩, rfl⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Transfer
end
