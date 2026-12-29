module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Sheet.Mirror.Horizontal.Transfer.Norm
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Cone.Spatial
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! Read opposite time half spaces in the plane Hilbert space and keep
the signed transverse shift in the resulting matrix coefficient. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Sheet.Mirror.Horizontal

open MeasureTheory StatisticalMechanics CenterPlane
open NonGaussian (betaChi)
open Stiffness.Markov (lower upper mirror mirror_apply)
open QFTInfra.LatticeMaximalCorrelation (axisReflection)
open Scaling.Thermal.Bond (shift_preserves)
open Scaling.Equator.Loop.Time.Light.Plane (Whole forward)
open Time (Bounded readLp readLp_ae translate)
open scoped ComplexConjugate InnerProductSpace

local notation "Config" => SpinConfiguration 2

variable {ν : ProbabilityMeasure Config} {F G : Config → ℂ}

/-- Centering the upper half space also centers its reflection. -/
private theorem center_reflect (d : ℤ) (σ : Config) :
    shift (Pi.single 0 (-d)) (reflection 0 0 σ) =
      reflection 0 d (shift (Pi.single 0 (-d)) σ) := by
  funext x
  change σ (mirror 0 0 ((Pi.single 0 (-d) : Site) + x)) =
    σ ((Pi.single 0 (-d) : Site) + mirror 0 d x)
  apply congrArg σ
  funext i
  by_cases hi : i = 0
  · subst i
    simp only [mirror_apply, Pi.add_apply, Pi.single_eq_same]
    omega
  · change axisReflection 0 (2 * (0 : ℤ)) ((Pi.single 0 (-d) : Site) + x) i =
      (Pi.single 0 (-d) : Site) i + axisReflection 0 (2 * d) x i
    simp [axisReflection, hi]

private theorem centered_square (hν : IsFreeBoundaryState betaChi ν) (d : ℤ)
    (hG : Measurable G) :
    (∫ σ, translate (-d) G σ * conj (translate (-d) G (reflection 0 0 σ)) ∂ν.toMeasure) =
      ∫ σ, G σ * conj (G (reflection 0 d σ)) ∂ν.toMeasure := by
  let H (σ : Config) := G σ * conj (G (reflection 0 d σ))
  let t : Site := Pi.single 0 (-d)
  have hm : Measurable H := hG.mul (Complex.continuous_conj.measurable.comp
    (hG.comp (reflection_preserving hν 0 d).measurable))
  have hp := shift_preserves hν t
  have hint := integral_map (μ := ν.toMeasure) hp.measurable.aemeasurable hm.aestronglyMeasurable
  rw [hp.map_eq] at hint
  refine (integral_congr_ae (.of_forall fun σ => ?_)).trans hint.symm
  change G (shift t σ) * conj (G (shift t (reflection 0 0 σ))) =
    G (shift t σ) * conj (G (reflection 0 d (shift t σ)))
  rw [center_reflect]

private theorem future_shift (b : Site) (hb : b 0 = 0)
    (hG : Measurable[observed 2 (upper 0 0)] G) :
    Measurable[observed 2 (upper 0 0)] (G ∘ shift b) := by
  apply measurable_observed ((hG.mono (observed_le 2 _) le_rfl).comp (continuous_shift _).measurable)
  intro σ τ hστ
  apply dependsOn_of_observed hG
  intro x hx
  apply hστ
  change 0 ≤ x 0 at hx
  change 0 ≤ (b + x) 0
  simpa [hb] using hx

private theorem project_shifted_future (hν : IsFreeBoundaryState betaChi ν) (b : Site) (hb : b 0 = 0)
    (hG : Measurable[observed 2 (upper 0 0)] G) (hGb : Bounded G) :
    Time.project (readLp ν (G ∘ shift b) (future_shift b hb hG) (hGb.comp _)) =
      Cone.spatial hν b hb (Time.project (readLp ν G hG hGb)) := by
  have he : readLp ν (G ∘ shift b) (future_shift b hb hG) (hGb.comp _) =
      Cone.bulkTranslate hν b (readLp ν G hG hGb) := by
    apply Lp.ext
    exact (readLp_ae ν _ (future_shift b hb hG) (hGb.comp _)).trans
      (((Cone.bulkTranslate_ae hν b _).trans
        ((shift_preserves hν b).quasiMeasurePreserving.ae_eq_comp (readLp_ae ν G hG hGb))).symm)
  rw [he]
  exact (Cone.spatial_project hν b hb _).symm

theorem transfer_spatial (hν : IsFreeBoundaryState betaChi ν) {d : ℤ} (hd : 0 ≤ d)
    (hF : Measurable[observed 2 (half false 0 0)] F)
    (hG : Measurable[observed 2 (half true 0 d)] G) (hFb : Bounded F) (hGb : Bounded G)
    (hFr : ‖∫ σ, F σ * conj (F (reflection 0 0 σ)) ∂ν.toMeasure‖ ≤ 1)
    (hGr : ‖∫ σ, G σ * conj (G (reflection 0 d σ)) ∂ν.toMeasure‖ ≤ 1) :
    ∃ x y : Whole ν, ‖x‖ ≤ 1 ∧ ‖y‖ ≤ 1 ∧ ∀ (b : Site) (hb : b 0 = 0),
      (∫ σ, F σ * G (shift b σ) ∂ν.toMeasure) =
        inner ℂ x (Cone.spatial hν b hb ((forward hν ^ d.toNat) y)) := by
  let U (σ : Config) := conj (F σ)
  let V := translate (-d) G
  have hU : Measurable[observed 2 (lower 0 0)] U := Complex.continuous_conj.measurable.comp hF
  have hUb : Bounded U := by
    obtain ⟨C, hC⟩ := hFb
    exact ⟨C, fun σ => by simpa only [U, Complex.norm_conj] using hC σ⟩
  have hUr : ‖∫ σ, U σ * conj (U (reflection 0 0 σ)) ∂ν.toMeasure‖ ≤ 1 := by
    simpa only [← integral_conj, map_mul, U] using
      (show ‖conj (∫ σ, F σ * conj (F (reflection 0 0 σ)) ∂ν.toMeasure)‖ ≤ 1 by
        rwa [Complex.norm_conj])
  have hV : Measurable[observed 2 (upper 0 0)] V := by
    have h := Time.translate_upper (c := d) hG (-d)
    rw [show -d + d = (0 : ℤ) by omega] at h
    exact h
  have hVb : Bounded V := hGb.comp _
  have hVr : ‖∫ σ, V σ * conj (V (reflection 0 0 σ)) ∂ν.toMeasure‖ ≤ 1 := by
    simpa only [V, centered_square hν d (hG.mono (observed_le 2 _) le_rfl)] using hGr
  let x := Time.project (readLp ν U hU hUb)
  let y := Time.project (readLp ν V hV hVb)
  have hG₀ : Measurable[observed 2 (upper 0 0)] G := hG.mono
    (observed_mono fun _ hz => hd.trans hz) le_rfl
  have hVG : translate (d.toNat : ℤ) V = G := by
    dsimp only [V]
    rw [Int.toNat_of_nonneg hd, Time.translate_add, add_neg_cancel, Time.translate_zero]
  have hVG₀ : Measurable[observed 2 (upper 0 0)] (translate (d.toNat : ℤ) V) := hVG.symm ▸ hG₀
  have hread : readLp ν G hG₀ hGb =
      readLp ν (translate (d.toNat : ℤ) V) hVG₀ (hVb.comp _) := by
    apply Lp.ext
    filter_upwards [readLp_ae ν G hG₀ hGb, readLp_ae ν _ hVG₀ (hVb.comp _)] with σ h₁ h₂
    rw [h₁, h₂, hVG]
  have hproj : Time.project (readLp ν G hG₀ hGb) = (forward hν ^ d.toNat) y := by
    rw [hread]
    exact Time.future_read hν d.toNat V hV hVb hVG₀
  refine ⟨x, y, project_le_one hν (b := false) hU hUb hUr,
    project_le_one hν (b := true) hV hVb hVr, ?_⟩
  intro b hb
  let u := readLp ν U hU hUb
  let v := readLp ν (G ∘ shift b) (future_shift b hb hG₀) (hGb.comp _)
  have hu : u ∈ lpMeas ℂ ℂ (observed 2 (lower 0 0)) 2 ν.toMeasure :=
    mem_lpMeas_iff_aestronglyMeasurable.mpr ⟨U, hU.stronglyMeasurable, readLp_ae ν U hU hUb⟩
  have hv : v ∈ lpMeas ℂ ℂ (observed 2 (upper 0 0)) 2 ν.toMeasure :=
    mem_lpMeas_iff_aestronglyMeasurable.mpr
      ⟨_, (future_shift b hb hG₀).stronglyMeasurable, readLp_ae ν _ _ _⟩
  have hsp : Time.project v = Cone.spatial hν b hb ((forward hν ^ d.toNat) y) :=
    (project_shifted_future hν b hb hG₀ hGb).trans (congrArg (Cone.spatial hν b hb) hproj)
  calc
    _ = inner ℂ u v := by
      simp only [u, v, Time.readLp_inner, U, Complex.star_def, starRingEnd_self_apply,
        Function.comp_apply]
    _ = inner ℂ u (Time.project v).val := Time.cross_inner hν hu hv
    _ = inner ℂ x (Time.project v) := (Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right _ _).symm
    _ = _ := by rw [hsp]

/-- Transverse shifts by even lattice steps use the same two unit-bounded vectors. -/
theorem transfer (hν : IsFreeBoundaryState betaChi ν) {m n : ℤ} (hmn : m ≤ n)
    (hF : Measurable[observed 2 (half false 0 0)] F)
    (hG : Measurable[observed 2 (half true 0 (n - m))] G) (hFb : Bounded F) (hGb : Bounded G)
    (hFr : ‖∫ σ, F σ * conj (F (reflection 0 0 σ)) ∂ν.toMeasure‖ ≤ 1)
    (hGr : ‖∫ σ, G σ * conj (G (reflection 0 (n - m) σ)) ∂ν.toMeasure‖ ≤ 1) :
    ∃ x y : Whole ν, ‖x‖ ≤ 1 ∧ ‖y‖ ≤ 1 ∧ ∀ j : ℤ,
      (∫ σ, F σ * G (shift (Pi.single (1 : Fin 3) (-2 * j)) σ) ∂ν.toMeasure) =
        inner ℂ x (Cone.spatial hν (Pi.single (1 : Fin 3) (-2 * j))
          (by simp) ((forward hν ^ (n - m).toNat) y)) := by
  obtain ⟨x, y, hx, hy, h⟩ :=
    transfer_spatial hν (sub_nonneg.mpr hmn) hF hG hFb hGb hFr hGr
  exact ⟨x, y, hx, hy, fun j => h (Pi.single (1 : Fin 3) (-2 * j)) (by simp)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Sheet.Mirror.Horizontal
end
