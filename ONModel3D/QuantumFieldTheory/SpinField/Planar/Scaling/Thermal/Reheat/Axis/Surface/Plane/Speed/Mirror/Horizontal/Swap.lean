module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Speed.Mirror.Time.Markov
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Sheet.Mirror.Horizontal.Swap
import Mathlib.Tactic.Linarith

/-! Exchanging the horizontal coordinate with time preserves the
reflected pairing. Its two projected vectors have norm at most one. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Speed.Mirror.Horizontal

open Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Equator.Loop.Time Equator.Loop.Time.Light
open Equator.Plane.Bridge (Config)
open Length (Band)
open scoped Topology InnerProductSpace

open CenterPlane
open Stiffness.Markov (level lower upper mirror reindex)
open scoped ComplexConjugate ComplexInnerProductSpace

open Recovery.Plane (face face_le)
open Recovery.Plane.Sheet.Mirror (half reflection mean)
open Recovery.Plane.Sheet.Mirror.Time (Bounded bounded_memLp project readLp readLp_ae
  readLp_inner translate translate_upper translate_zero translate_add)

variable (β : Band)
local notation "ρ" => (XY.freeState β)
local notation "μ" => ProbabilityMeasure.toMeasure (XY.freeState β)

open QFTInfra.LatticeMaximalCorrelation (signedPermutation)
open Recovery.Plane.Sheet.Mirror.Horizontal (chart chart_apply chart_embedding chart_reflection
  chart_side chart_shift)

private theorem chart_preserving (m : ℤ) :
    MeasurePreserving (reindex (N := 2) (chart m)) μ μ := by
  have hc := (Length.input β).reflected.cubic
    (Equiv.swap (0 : Fin 3) 1) (fun _ => 1) (fun _ => Or.inl rfl)
  have h := hc.comp (shift_preserves β (Pi.single 0 (-m)))
  convert h using 1
  funext σ x
  change σ (chart m x) = σ (Pi.single 0 (-m) + signedPermutation (Equiv.swap 0 1) (fun _ => 1) x)
  apply congrArg σ
  funext i
  simp only [chart_apply, Pi.add_apply, signedPermutation, one_mul]

private theorem reflected_integral (m c : ℤ) (F : Config → ℂ) :
    (∫ σ, (F ∘ reindex (chart m)) σ * conj ((F ∘ reindex (chart m)) (reflection 0 (c-m) σ))
      ∂μ) = ∫ σ, F σ * conj (F (reflection 1 c σ)) ∂μ := by
  simpa only [Function.comp_apply, chart_reflection] using
    (chart_preserving β m).integral_comp (chart_embedding m)
      (fun σ => F σ * conj (F (reflection 1 c σ)))

/-- A horizontal Gram pairing becomes the time-axis pairing with the
same reflected estimates and with the translation now in direction one. -/
theorem swap (m n : ℤ) {F G : Config → ℂ}
    (hF : Measurable[observed 2 (half false 1 m)] F)
    (hG : Measurable[observed 2 (half true 1 n)] G)
    (hFb : Bounded F) (hGb : Bounded G)
    (hFr : ‖∫ σ, F σ * conj (F (reflection 1 m σ)) ∂μ‖ ≤ 1)
    (hGr : ‖∫ σ, G σ * conj (G (reflection 1 n σ)) ∂μ‖ ≤ 1) :
    ∃ F' G' : Config → ℂ, Bounded F' ∧ Bounded G' ∧
      Measurable[observed 2 (half false 0 0)] F' ∧
      Measurable[observed 2 (half true 0 (n-m))] G' ∧
      ‖∫ σ, F' σ * conj (F' (reflection 0 0 σ)) ∂μ‖ ≤ 1 ∧
      ‖∫ σ, G' σ * conj (G' (reflection 0 (n-m) σ)) ∂μ‖ ≤ 1 ∧
      ∀ j : ℤ, (∫ σ, F σ * translate (-2*j) G σ ∂μ) =
        ∫ σ, F' σ * G' (shift (Pi.single (1 : Fin 3) (-2*j)) σ) ∂μ := by
  refine ⟨F ∘ reindex (chart m), G ∘ reindex (chart m), hFb.comp _, hGb.comp _,
    ?_, chart_side m n true hG, ?_, ?_, fun j => ?_⟩
  · exact (sub_self m) ▸ chart_side m m false hF
  · simpa only [sub_self] using (show ‖∫ σ, (F ∘ reindex (chart m)) σ *
        conj ((F ∘ reindex (chart m)) (reflection 0 (m-m) σ)) ∂μ‖ ≤ 1 by
      rwa [reflected_integral β m m F])
  · rwa [reflected_integral β m n G]
  have h := (chart_preserving β m).integral_comp (chart_embedding m)
    (fun σ => F σ * G (shift (Pi.single (0 : Fin 3) (-2*j)) σ))
  simpa only [Function.comp_apply, Recovery.Plane.Sheet.Mirror.Time.translate, chart_shift] using h.symm

theorem project_le_one
    {F : Config → ℂ} {b : Bool} (hF : Measurable[observed 2 (half b 0 0)] F) (hFb : Bounded F)
    (hunit : ‖∫ σ, F σ * conj (F (reflection 0 0 σ)) ∂μ‖ ≤ 1) :
    ‖project (readLp ρ F hF hFb)‖ ≤ 1 := by
  let u := project (readLp ρ F hF hFb)
  have hmem := bounded_memLp ρ (hF.mono (observed_le 2 _) le_rfl) hFb
  have hmean : ⇑u.val =ᵐ[μ] mean ρ 0 0 F :=
    hmem.condExpL2_ae_eq_condExp (𝕜 := ℂ) face_le
  have hF' : Measurable[observed 2 (half (!(!b)) 0 0)] F := by cases b <;> exact hF
  have hs := reflected_square β (b := !b) hmem hF'
  have hsq : (‖u‖ ^ 2 : ℝ) = ∫ σ, ‖mean ρ 0 0 F σ‖ ^ 2 ∂μ := by
    change ‖u.val‖ ^ 2 = _
    have he := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) u.val
    rw [L2.inner_def] at he
    simp only [inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow, integral_ofReal] at he
    refine (Complex.ofReal_injective he).symm.trans (integral_congr_ae ?_)
    filter_upwards [hmean] with σ hσ
    rw [hσ]
  rw [hs, Complex.norm_real, Real.norm_eq_abs, ← hsq, abs_of_nonneg (sq_nonneg _)] at hunit
  change ‖u‖ ≤ 1
  nlinarith only [hunit, norm_nonneg u]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Speed.Mirror.Horizontal
end
