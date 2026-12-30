module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Speed.Mirror.Horizontal.Swap
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Cone.Spatial
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Sheet.Mirror.Horizontal.Transfer
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! A pair of opposite time half spaces gives a whole-plane transfer
coefficient, keeping all transverse spatial translations. -/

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

open Recovery.Plane.Sheet.Mirror.Horizontal (center_reflect future_shift)

variable {F G : Config → ℂ}

private theorem centered_square (d : ℤ)
    (hG : Measurable G) :
    (∫ σ, translate (-d) G σ * conj (translate (-d) G (reflection 0 0 σ)) ∂μ) =
      ∫ σ, G σ * conj (G (reflection 0 d σ)) ∂μ := by
  let H (σ : Config) := G σ * conj (G (reflection 0 d σ))
  let t : Site := Pi.single 0 (-d)
  have hm : Measurable H := hG.mul (Complex.continuous_conj.measurable.comp
    (hG.comp (reflection_preserving β 0 d).measurable))
  have hp := shift_preserves β t
  have hint := integral_map («μ» := μ) hp.measurable.aemeasurable hm.aestronglyMeasurable
  rw [hp.map_eq] at hint
  refine (integral_congr_ae (.of_forall fun σ => ?_)).trans hint.symm
  change G (shift t σ) * conj (G (shift t (reflection 0 0 σ))) =
    G (shift t σ) * conj (G (reflection 0 d (shift t σ)))
  rw [center_reflect]

private theorem project_shifted_future (b : Site) (hb : b 0 = 0)
    (hG : Measurable[observed 2 (upper 0 0)] G) (hGb : Bounded G) :
    project (readLp ρ (G ∘ shift b) (future_shift b hb hG) (hGb.comp _)) =
      Cone.spatial β b hb (project (readLp ρ G hG hGb)) := by
  have he : readLp ρ (G ∘ shift b) (future_shift b hb hG) (hGb.comp _) =
      Cone.bulkTranslate β b (readLp ρ G hG hGb) := by
    apply Lp.ext
    exact (readLp_ae ρ _ (future_shift b hb hG) (hGb.comp _)).trans
      (((Cone.bulkTranslate_ae β b _).trans
        ((shift_preserves β b).quasiMeasurePreserving.ae_eq_comp (readLp_ae ρ G hG hGb))).symm)
  rw [he]
  exact (Cone.spatial_project β b hb _).symm

theorem transfer_spatial {d : ℤ} (hd : 0 ≤ d)
    (hF : Measurable[observed 2 (half false 0 0)] F)
    (hG : Measurable[observed 2 (half true 0 d)] G) (hFb : Bounded F) (hGb : Bounded G)
    (hFr : ‖∫ σ, F σ * conj (F (reflection 0 0 σ)) ∂μ‖ ≤ 1)
    (hGr : ‖∫ σ, G σ * conj (G (reflection 0 d σ)) ∂μ‖ ≤ 1) :
    ∃ x y : Whole β, ‖x‖ ≤ 1 ∧ ‖y‖ ≤ 1 ∧ ∀ (b : Site) (hb : b 0 = 0),
      (∫ σ, F σ * G (shift b σ) ∂μ) =
        inner ℂ x (Cone.spatial β b hb ((forward β ^ d.toNat) y)) := by
  let U (σ : Config) := conj (F σ)
  let V := translate (-d) G
  have hU : Measurable[observed 2 (lower 0 0)] U := Complex.continuous_conj.measurable.comp hF
  have hUb : Bounded U := by
    obtain ⟨C, hC⟩ := hFb
    exact ⟨C, fun σ => by simpa only [U, Complex.norm_conj] using hC σ⟩
  have hUr : ‖∫ σ, U σ * conj (U (reflection 0 0 σ)) ∂μ‖ ≤ 1 := by
    simpa only [← integral_conj, map_mul, U] using
      (show ‖conj (∫ σ, F σ * conj (F (reflection 0 0 σ)) ∂μ)‖ ≤ 1 by
        rwa [Complex.norm_conj])
  have hV : Measurable[observed 2 (upper 0 0)] V := by
    have h := translate_upper (c := d) hG (-d)
    rw [show -d + d = (0 : ℤ) by omega] at h
    exact h
  have hVb : Bounded V := hGb.comp _
  have hVr : ‖∫ σ, V σ * conj (V (reflection 0 0 σ)) ∂μ‖ ≤ 1 := by
    simpa only [V, centered_square β d (hG.mono (observed_le 2 _) le_rfl)] using hGr
  let x := project (readLp ρ U hU hUb)
  let y := project (readLp ρ V hV hVb)
  have hG₀ : Measurable[observed 2 (upper 0 0)] G := hG.mono
    (observed_mono fun _ hz => hd.trans hz) le_rfl
  have hVG : translate (d.toNat : ℤ) V = G := by
    dsimp only [V]
    rw [Int.toNat_of_nonneg hd, Recovery.Plane.Sheet.Mirror.Time.translate_add,
      add_neg_cancel, Recovery.Plane.Sheet.Mirror.Time.translate_zero]
  have hVG₀ : Measurable[observed 2 (upper 0 0)] (translate (d.toNat : ℤ) V) := hVG.symm ▸ hG₀
  have hread : readLp ρ G hG₀ hGb =
      readLp ρ (translate (d.toNat : ℤ) V) hVG₀ (hVb.comp _) := by
    apply Lp.ext
    filter_upwards [readLp_ae ρ G hG₀ hGb, readLp_ae ρ _ hVG₀ (hVb.comp _)] with σ h₁ h₂
    rw [h₁, h₂, hVG]
  have hproj : project (readLp ρ G hG₀ hGb) = (forward β ^ d.toNat) y := by
    rw [hread]
    exact Time.future_read β d.toNat V hV hVb hVG₀
  refine ⟨x, y, project_le_one β (b := false) hU hUb hUr,
    project_le_one β (b := true) hV hVb hVr, ?_⟩
  intro b hb
  let u := readLp ρ U hU hUb
  let v := readLp ρ (G ∘ shift b) (future_shift b hb hG₀) (hGb.comp _)
  have hu : u ∈ lpMeas ℂ ℂ (observed 2 (lower 0 0)) 2 μ :=
    mem_lpMeas_iff_aestronglyMeasurable.mpr ⟨U, hU.stronglyMeasurable, readLp_ae ρ U hU hUb⟩
  have hv : v ∈ lpMeas ℂ ℂ (observed 2 (upper 0 0)) 2 μ :=
    mem_lpMeas_iff_aestronglyMeasurable.mpr
      ⟨_, (future_shift b hb hG₀).stronglyMeasurable, readLp_ae ρ _ _ _⟩
  have hsp : project v = Cone.spatial β b hb ((forward β ^ d.toNat) y) :=
    (project_shifted_future β b hb hG₀ hGb).trans (congrArg (Cone.spatial β b hb) hproj)
  calc
    _ = inner ℂ u v := by
      simp only [u, v, readLp_inner, U, Complex.star_def, starRingEnd_self_apply,
        Function.comp_apply]
    _ = inner ℂ u (project v).val := Time.cross_inner β hu hv
    _ = inner ℂ x (project v) := (Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right _ _).symm
    _ = _ := by rw [hsp]

/-- Transverse shifts by even lattice steps use the same two unit-bounded vectors. -/
theorem transfer {m n : ℤ} (hmn : m ≤ n)
    (hF : Measurable[observed 2 (half false 0 0)] F)
    (hG : Measurable[observed 2 (half true 0 (n - m))] G) (hFb : Bounded F) (hGb : Bounded G)
    (hFr : ‖∫ σ, F σ * conj (F (reflection 0 0 σ)) ∂μ‖ ≤ 1)
    (hGr : ‖∫ σ, G σ * conj (G (reflection 0 (n - m) σ)) ∂μ‖ ≤ 1) :
    ∃ x y : Whole β, ‖x‖ ≤ 1 ∧ ‖y‖ ≤ 1 ∧ ∀ j : ℤ,
      (∫ σ, F σ * G (shift (Pi.single (1 : Fin 3) (-2 * j)) σ) ∂μ) =
        inner ℂ x (Cone.spatial β (Pi.single (1 : Fin 3) (-2 * j))
          (by simp) ((forward β ^ (n - m).toNat) y)) := by
  obtain ⟨x, y, hx, hy, h⟩ :=
    transfer_spatial β (sub_nonneg.mpr hmn) hF hG hFb hGb hFr hGr
  exact ⟨x, y, hx, hy, fun j => h (Pi.single (1 : Fin 3) (-2 * j)) (by simp)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Speed.Mirror.Horizontal
end
