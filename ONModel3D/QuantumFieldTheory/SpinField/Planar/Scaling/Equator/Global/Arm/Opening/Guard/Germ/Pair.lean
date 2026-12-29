module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Opening.Guard.Germ.Vector
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Opening.Guard.Germ.Spectrum
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Smooth.Exterior.Bounded
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Strong.Exterior.Definition
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-! # Reflected pairings of half-space readings

These are the properties of the field law used for the germ of a line. The
reflected pairing of two readings of an open half space is positive. It obeys
the four-corner inequality for displacements in a plane through the normal,
and is analytic in the tangent displacement. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Opening.Guard.Germ

open Critical Critical.Interaction MeasureTheory Filter QFTInfra.Foundation
open Critical.Rotation (Reflected half orbit orbitOffset orbitOffset_val JointMirrors Plane
  coordinate_single realOrbit_zero)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (coordinateFieldMirror coordinatePacketTransverse)
open Scaling.FirstZero (RegularLaw)
open Recovery.Strong.Magnetic (info info_le)
open Stress.Shear.Net (Space)
open QFTInfra.WightmanAxiom (JointDistribution)
open scoped Topology InnerProductSpace

/-- The field law with its moments, all coordinate and diagonal mirrors, the
decay of correlations and the absence of information on one plane. -/
structure Setting (μ : FieldLaw 2) (M : MomentFamily 2) (W : JointDistribution 2 (Fin 2)) :
    Prop where
  regular : RegularLaw μ
  represents : Reconstructs μ M W
  mirrors : JointMirrors M
  far : ∃ C : ℝ, 0 < C ∧ Recovery.Smooth.Exterior.Bounded μ C
  plane : ∀ X : Field 2 → ℝ, Recovery.Strong.Exterior.Cylinder Set.univ X →
    ∃ Y : Field 2 → ℝ, Measurable[info (side 1) ⊔ info (closure (side 1))ᶜ] Y ∧
      X =ᵐ[μ.toMeasure] Y

variable {μ : FieldLaw 2} {M : MomentFamily 2} {W : JointDistribution 2 (Fin 2)} {i : Fin 3}
    {F G : Field 2 → ℝ}

theorem Setting.preserving (hs : Setting μ M W) (g : Move) :
    MeasurePreserving g.act μ.toMeasure μ.toMeasure :=
  Move.preserving hs.regular hs.represents g

/-- A square-integrable reading of an open half space. -/
structure Half (μ : FieldLaw 2) (i : Fin 3) (F : Field 2 → ℝ) : Prop where
  local_info : Measurable[info (side i)] F
  memLp : MemLp F 2 μ.toMeasure

/-- The pairing of a reflected and a translated reading. -/
def cross (μ : FieldLaw 2) (i : Fin 3) (F G : Field 2 → ℝ) (v : Point 2) : ℝ :=
  ∫ ω, F ((mirror i).act ω) * G ((shift (-v)).act ω) ∂μ.toMeasure

/-- One choice of vectors represents all pairings and displacements. -/
theorem Setting.vectors (hs : Setting μ M W) (i : Fin 3) :
    ∃ J : (Field 2 → ℝ) → (hs.mirrors.axis i).gram.Space, ∀ F G, Half μ i F → Half μ i G →
      ∀ t : ℝ, 0 ≤ t → ∀ y : Plane, ⟪J F, orbit (hs.mirrors.axis i) t y (J G)⟫_ℂ =
        (cross μ i F G (t • Rotation.axis i + coordinatePacketTransverse i y) : ℂ) := by
  classical
  let h := hs.mirrors.axis i
  have he (F) (hF : Half μ i F) := exists_vector hs.regular hs.represents h
    (mem_region hs.regular hF.local_info hF.memLp)
  refine ⟨fun F => if hF : Half μ i F then (he F hF).choose else 0, fun F G hF hG t ht y => ?_⟩
  dsimp only
  rw [dite_eq_left hF, dite_eq_left hG]
  have ha := agree hs.regular hs.represents h (orbitOffset i t y)
    (he F hF).choose_spec (he G hG).choose_spec
  refine ha.trans (congrArg Complex.ofReal ?_)
  rw [orbitOffset_val i ht, L2.inner_def]
  have hu := hs.preserving (mirror i)
  have hv := hs.preserving (shift (-(t • Rotation.axis i + coordinatePacketTransverse i y)))
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_compMeasurePreserving (hF.memLp.toLp F) hu,
    hu.quasiMeasurePreserving.ae hF.memLp.coeFn_toLp,
    Lp.coeFn_compMeasurePreserving (hG.memLp.toLp G) hv,
    hv.quasiMeasurePreserving.ae hG.memLp.coeFn_toLp] with ω h₁ h₂ h₃ h₄
  rw [Real.inner_apply]
  exact congrArg₂ (· * ·) (h₁.trans h₂) (h₃.trans h₄)

theorem Setting.vectors_zero (hs : Setting μ M W) (i : Fin 3) :
    ∃ J : (Field 2 → ℝ) → (hs.mirrors.axis i).gram.Space, ∀ F G, Half μ i F → Half μ i G →
      ⟪J F, J G⟫_ℂ = (cross μ i F G 0 : ℂ) := by
  obtain ⟨J, hJ⟩ := hs.vectors i
  refine ⟨J, fun F G hF hG => ?_⟩
  have h := hJ F G hF hG 0 le_rfl 0
  rw [show orbit (hs.mirrors.axis i) 0 0 (J G) = J G from realOrbit_zero _ _, zero_smul, map_zero,
    add_zero] at h
  exact h

theorem Setting.cross_nonneg (hs : Setting μ M W) (hF : Half μ i F) : 0 ≤ cross μ i F F 0 := by
  obtain ⟨J, hJ⟩ := hs.vectors_zero i
  have h := congrArg Complex.re (hJ F F hF hF)
  rw [Complex.ofReal_re] at h
  exact h ▸ inner_self_nonneg (𝕜 := ℂ)

theorem Setting.cross_mean (hs : Setting μ M W) (hF : Half μ i F) (hG : Half μ i G) :
    2 * cross μ i F G 0 ≤ cross μ i F F 0 + cross μ i G G 0 := by
  obtain ⟨J, hJ⟩ := hs.vectors_zero i
  have h {F G} (hF : Half μ i F) (hG : Half μ i G) :
      cross μ i F G 0 = (⟪J F, J G⟫_ℂ).re := by rw [hJ F G hF hG, Complex.ofReal_re]
  have hs' := norm_sub_sq (𝕜 := ℂ) (J F) (J G)
  have h₁ : (⟪J F, J F⟫_ℂ).re = ‖J F‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) _
  have h₂ : (⟪J G, J G⟫_ℂ).re = ‖J G‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) _
  rw [h hF hG, h hF hF, h hG hG, h₁, h₂]
  change _ = ‖J F‖ ^ 2 - 2 * (⟪J F, J G⟫_ℂ).re + ‖J G‖ ^ 2 at hs'
  linarith only [hs', sq_nonneg ‖J F - J G‖]

/-- A reading of zero reflected norm pairs to zero with the half space. -/
theorem Setting.cross_zero (hs : Setting μ M W) (hF : Half μ i F) (hG : Half μ i G)
    (hz : cross μ i G G 0 = 0) : cross μ i F G 0 = 0 := by
  obtain ⟨J, hJ⟩ := hs.vectors_zero i
  have h₀ := hJ G G hG hG
  rw [hz, Complex.ofReal_zero, inner_self_eq_zero] at h₀
  have h := hJ F G hF hG
  rw [h₀, inner_zero_right] at h
  exact Complex.ofReal_injective h.symm

private theorem place_zero (t b : ℝ) : t • Rotation.axis 0 +
    coordinatePacketTransverse 0 (EuclideanSpace.single 0 b) = ![t, b, 0] := by
  rw [coordinate_single]
  ext k
  fin_cases k <;> simp [Rotation.axis, Fin.succAbove]

private theorem place_one (t b : ℝ) : t • Rotation.axis 1 +
    coordinatePacketTransverse 1 (EuclideanSpace.single 0 b) = ![b, t, 0] := by
  rw [coordinate_single]
  ext k
  fin_cases k <;> simp [Rotation.axis, Fin.succAbove]

theorem Setting.four (hs : Setting μ M W) (hF : Half μ 0 F) {t d : ℝ} (hd : 0 ≤ d)
    (ht : d ≤ t) : 4 * cross μ 0 F F ![t, 0, 0] ≤ cross μ 0 F F ![t + d, 0, 0] +
      cross μ 0 F F ![t - d, 0, 0] + cross μ 0 F F ![t, d, 0] + cross μ 0 F F ![t, -d, 0] := by
  obtain ⟨J, hJ⟩ := hs.vectors 0
  have h {s : ℝ} (hs' : 0 ≤ s) (b : ℝ) : (Rotation.coefficient (hs.mirrors.axis 0) (J F) s
      (EuclideanSpace.single 0 b)).re = cross μ 0 F F ![s, b, 0] := by
    rw [Rotation.coefficient, hJ F F hF hF s hs', Complex.ofReal_re, place_zero]
  have hf := four_corners hs.mirrors (J F) hd ht 0
  have hz : (0 : Plane) = EuclideanSpace.single 0 0 := by
    ext k
    rw [PiLp.single_apply, ite_self]
    rfl
  rw [hz, h (hd.trans ht), h (add_nonneg (hd.trans ht) hd), h (sub_nonneg.mpr ht),
    h (hd.trans ht), h (hd.trans ht)] at hf
  exact hf

theorem Setting.analytic (hs : Setting μ M W) (hF : Half μ 1 F) (hG : Half μ 1 G) {t : ℝ}
    (ht : 0 < t) : AnalyticOnNhd ℝ (fun u : ℝ => cross μ 1 F G ![u, t, 0]) Set.univ := by
  obtain ⟨J, hJ⟩ := hs.vectors 1
  intro u hu
  have ha := orbit_analytic hs.mirrors (J F) (J G) ht 0 u hu
  refine ((Complex.reCLM.analyticAt _).comp ha).congr (.of_forall fun s => ?_)
  change (⟪J F, orbit (hs.mirrors.axis 1) t (EuclideanSpace.single 0 s) (J G)⟫_ℂ).re = _
  rw [hJ F G hF hG t ht.le, Complex.ofReal_re, place_one]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Opening.Guard.Germ
end
