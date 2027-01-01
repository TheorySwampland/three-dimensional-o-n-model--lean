module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Site.Radial.High
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Site.Height.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Visit.Source.Symmetry.Law
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The fourth moment of one fixed probe bounds the unprojected error in both
colors, independently of the finite approximation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.SiteData

open Critical Reference MeasureTheory Filter
open QFTInfra.Foundation (Point)
open Recovery.Letter Recovery.Layer.Match
open Recovery.Strong.Magnetic (info info_le)
open Letter.Packet.Field.Annulus (band within beyond)
open Letter.Packet.Field.Plane.Vertex (affine)
open Chain.Scale.Report.Gain.Joining
open Meet.Marker (Second)
open Meet.Calibration (square_eq second_of_norm)
open scoped Topology Classical

variable {μ : FieldLaw 2} {δ C : ℝ}
    {x y : Point 2} {r : Spacing} {R : ℝ}
    {f g : Field 2 → ℝ}

open Critical.Interaction (Kernel radius)
open Spherical Spherical.Cell
open Recovery.Letter.Restart.Symmetry (Group3 bits)
open Letter.Packet.Field (Inside Near FiniteReadout)
open Letter.Packet.Sensor (Approaches)

variable {K : Kernel 2} {G : Reference.Source}
    {A : Type} [Fintype A] {U W : Reader (A × Tag.Bits)} {ψ : RealTest} {i : Fin 2}
    {p c a b lo hi : ℝ} {ρ : Group3 →* Equiv.Perm A}
    (s : Data μ K δ) (hg : Reference.Generates G μ)

open Meet.Restart.Tagged.Omit (transform)
open Letter.Packet.Field.Annulus.Symmetry (Internal)
open Recovery.Letter.Restart.Symmetry (Signed)

theorem transform_spin (g : Internal) (ψ : RealTest) (i : Fin 2) (ω : Field 2) :
    spin ψ i (transform (1,g) ω) = g.sign i * spin ψ (g.perm i) ω := by
  unfold spin
  rw [← smul_eq_mul,← map_smul]
  apply congrArg ω
  apply SchwartzMap.ext
  intro z
  change Recovery.Letter.Restart.Symmetry.spin g
    (componentTest (N := 2) i ψ ((Recovery.Letter.Restart.Symmetry.point 1).symm z)) =
    g.sign i • componentTest (N := 2) (g.perm i) ψ z
  rw [map_one]
  exact Recovery.Letter.Restart.Symmetry.spin_component g i ψ z

include s in
theorem spin_moment (ho : SignedLaw μ) (hC : fourth μ ψ ≤ C)
    (i : Fin 2) : Second μ.toMeasure (spin ψ i) (1+C) := by
  let g : Internal := ⟨Equiv.swap 0 i,fun _ => false⟩
  have hp := ho.transform_ae s.covariance (1,g)
  have he : (∫ ω, spin ψ i ω ^ 2 ∂μ.toMeasure) = (∫ ω, spin ψ 0 ω ^ 2 ∂μ.toMeasure) := by
    have hm := integral_map (μ := μ.toMeasure) hp.measurable.aemeasurable
      (show AEStronglyMeasurable (fun ω => (spin ψ 0 ω)^2) _ from
        ((spin_continuous ψ 0).pow 2).aestronglyMeasurable)
    rw [hp.map_eq] at hm
    refine Eq.trans ?_ hm.symm
    apply integral_congr_ae
    refine .of_forall fun ω => ?_
    change spin ψ i ω ^ 2 = spin ψ 0 (transform (1,g) ω) ^ 2
    rw [transform_spin]
    simp [Signed.sign,g]
  have h₀ : 0 ≤ C := le_trans (integral_nonneg fun _ => by positivity) hC
  refine ⟨mem (spin_square s ψ i),he.trans_le ?_⟩
  have h₁ : Integrable (fun ω => spin ψ 0 ω ^ 4) μ.toMeasure := moment s ψ 4
  have h₂ : Integrable (fun ω => spin ψ 0 ω ^ 2) μ.toMeasure := moment s ψ 2
  refine (integral_mono h₂ ((integrable_const (1:ℝ)).add h₁) ?_).trans ?_
  · intro ω
    change spin ψ 0 ω ^ 2 ≤ 1 + spin ψ 0 ω ^ 4
    nlinarith only [sq_nonneg (spin ψ 0 ω ^ 2 - 1),sq_nonneg (spin ψ 0 ω)]
  simp only [Pi.add_apply]
  rw [integral_add (integrable_const _) h₁,integral_const,probReal_univ,one_smul]
  change 1 + fourth μ ψ ≤ _
  nlinarith only [hC,h₀,sq_nonneg C]

theorem motif_second (W : Reader (A × Tag.Bits)) (i : Fin 2) :
    Second μ.toMeasure (value W i) 1 := by
  have h : MemLp (value W i) 2 μ.toMeasure :=
    MemLp.of_bound (value_measurable W i).aestronglyMeasurable 1
      (.of_forall fun ω => (Real.norm_eq_abs _).trans_le (value_le ..))
  refine ⟨h,(integral_mono h.integrable_sq (integrable_const ((1:ℝ)^2)) ?_).trans_eq (by simp)⟩
  intro ω
  simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (value_le W i ω) 2

theorem error_second (h : Second μ.toMeasure (spin ψ i) C) (hC : 0 ≤ C)
    (W : Reader (A × Tag.Bits)) (hc : |c| ≤ b) :
    Second μ.toMeasure (Spherical.Cell.error ψ W c i) (1 + b*C) := by
  have h' := Meet.Calibration.multiply (-c) h hC
  rw [abs_neg] at h'
  have he : Spherical.Cell.error ψ W c i = value W i + (-c) • spin ψ i := by
    funext ω
    change value W i ω - c * spin ψ i ω = _ + -c * spin ψ i ω
    rw [neg_mul,sub_eq_add_neg]
  rw [he]
  exact Meet.Calibration.enlarge (Meet.Calibration.add (motif_second _ _) h' zero_le_one
    (mul_nonneg (abs_nonneg _) hC)) (by positivity)
    (add_le_add le_rfl (mul_le_mul_of_nonneg_right hc hC))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.SiteData
end
