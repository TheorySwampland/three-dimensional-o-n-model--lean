module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Spin.Leg.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Spin.Unity.Scale
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Plane.Vertex.Affine
import ONModel3D.StatisticalMechanics.Stiffness.Continuity.Turn
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-! The strong limit of the transported readings determines the limit
of their characteristic functions in the original normalized law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Spin

open Critical Filter MeasureTheory QFTInfra.Foundation
open Equator.Rigid (normalizedLaw)
open Letter.Packet.Field.Radial (Ambient System)
open Letter.Packet.Field.Plane
open scoped ENNReal Topology

private def phase (x : ℝ) : ℂ := Complex.exp (Complex.I * (x:ℂ))

private theorem phase_continuous : Continuous phase := by
  unfold phase
  fun_prop

private def characteristic {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (X : Lp ℝ 2 μ) : ℂ := ∫ ω, phase (X ω) ∂μ

private theorem characteristic_lipschitz {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] :
    LipschitzWith 1 (characteristic (μ := μ)) := by
  have hphase (X : Lp ℝ 2 μ) : Integrable (fun ω => phase (X ω)) μ :=
    Integrable.of_bound (phase_continuous.comp_aestronglyMeasurable (Lp.aestronglyMeasurable X))
      1 (.of_forall fun ω => (Complex.norm_exp_I_mul_ofReal (X ω)).le)
  have hL1 (X : Lp ℝ 2 μ) : (∫ ω, ‖X ω‖ ∂μ) ≤ ‖X‖ := by
    rw [integral_norm_eq_lintegral_eNorm (Lp.aestronglyMeasurable X),Lp.norm_def,
      ← eLpNorm_one_eq_lintegral_eNorm (Lp.aestronglyMeasurable X)]
    exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top X)
      (eLpNorm_le_eLpNorm_of_exponent_le (by norm_num : (1:ℝ≥0∞) ≤ 2))
  refine LipschitzWith.of_dist_le_mul fun X Y => ?_
  simp only [dist_eq_norm,NNReal.coe_one,one_mul,characteristic]
  rw [← integral_sub (hphase X) (hphase Y)]
  refine (norm_integral_le_integral_norm _).trans
    ((integral_mono_ae ((hphase X).sub (hphase Y)).norm
      ((Lp.memLp (X-Y)).norm.integrable (by norm_num)) ?_).trans (hL1 (X-Y)))
  filter_upwards [Lp.coeFn_sub X Y] with ω hω
  change ‖phase (X ω)-phase (Y ω)‖ ≤ ‖(X-Y) ω‖
  rw [hω,Pi.sub_apply,Real.norm_eq_abs]
  simpa only [phase,mul_comm Complex.I] using
    StatisticalMechanics.Stiffness.Continuity.norm_exp_sub_le (X ω) (Y ω)

variable {Q : FieldLaw 2} {Δ : ℝ}

private theorem characteristic_place (s : System Q Δ) (r : Spacing) (X : Ambient Q) :
    characteristic (Vertex.place s 0 r X) = characteristic X := by
  have hp := Vertex.preserving s 0 r
  have ha : Vertex.place s 0 r X =ᵐ[(normalizedLaw Q).toMeasure] X ∘ Vertex.affine Δ 0 r :=
    Lp.coeFn_compMeasurePreserving X hp
  let F := fun ω : Field 2 => phase (X ω)
  have hF : AEStronglyMeasurable F (Measure.map (Vertex.affine Δ 0 r) (normalizedLaw Q).toMeasure) := by
    rw [hp.map_eq]
    exact phase_continuous.comp_aestronglyMeasurable (Lp.aestronglyMeasurable X)
  have hb := integral_map hp.measurable.aemeasurable hF
  rw [hp.map_eq] at hb
  exact (integral_congr_ae (ha.mono fun ω hω => congrArg phase hω)).trans hb.symm

private theorem coeff_sum_ae (b : ℝ) (X : Fin 2 → Ambient Q) :
    ((∑ j, b • X j : Ambient Q) : Field 2 → ℝ) =ᵐ[(normalizedLaw Q).toMeasure]
      fun ω => ∑ j, b*X j ω := by
  have hx : ∀ᵐ ω ∂(normalizedLaw Q).toMeasure, ∀ j : Fin 2,
      (b • X j : Ambient Q) ω = b*X j ω :=
    ae_all_iff.mpr fun j => Lp.coeFn_smul b (X j)
  filter_upwards [Lp.coeFn_finsetSum Finset.univ (fun j => b • X j),hx] with ω hs hω
  rw [hs,Finset.sum_apply]
  exact Finset.sum_congr rfl fun j _ => hω j

/-- Each finite collection of readings uses the same measure-preserving
place map, so the characteristic function can be read before placing. -/
theorem pass (s : System Q Δ) (ψ : Fin 2 → RealTest)
    (u : Fin 2 → ℕ → Ambient Q) (a : ℕ → ℝ) (c : ℝ)
    (h : ∀ i, Tendsto (fun N => a N • Vertex.place s 0 (Unity.mesh N) (u i N))
      atTop (𝓝 (c • leg s i (ψ i)))) :
    Tendsto (fun N => ∫ ω,
      Complex.exp (Complex.I * ((∑ j, a N*u j N ω : ℝ):ℂ)) ∂(normalizedLaw Q).toMeasure)
      atTop (𝓝 (∫ ω, Complex.exp (Complex.I * ((c * ∑ j, ω (componentTest j (ψ j)) : ℝ):ℂ))
        ∂(normalizedLaw Q).toMeasure)) := by
  let U (N : ℕ) : Ambient Q := ∑ j, a N • Vertex.place s 0 (Unity.mesh N) (u j N)
  let X : Ambient Q := ∑ j, c • leg s j (ψ j)
  have hu : Tendsto U atTop (𝓝 X) := by
    simpa only [U,X,Fin.sum_univ_two] using (h 0).add (h 1)
  have hlim := characteristic_lipschitz.continuous.continuousAt.tendsto.comp hu
  have hleft (N : ℕ) : characteristic (U N) =
      ∫ ω, phase (∑ j, a N*u j N ω) ∂(normalizedLaw Q).toMeasure := calc
    characteristic (U N) = characteristic (Vertex.place s 0 (Unity.mesh N)
        (∑ j, a N • u j N)) := by
      simp only [U,map_sum,map_smul]
    _ = characteristic (∑ j, a N • u j N) := characteristic_place s (Unity.mesh N) _
    _ = _ := integral_congr_ae ((coeff_sum_ae (a N) (fun j => u j N)).mono
      fun _ hω => congrArg phase hω)
  have hright : characteristic X =
      ∫ ω, phase (c * ∑ j, ω (componentTest j (ψ j))) ∂(normalizedLaw Q).toMeasure := by
    have hx : ∀ᵐ ω ∂(normalizedLaw Q).toMeasure, ∀ j : Fin 2,
        leg s j (ψ j) ω = ω (componentTest j (ψ j)) := ae_all_iff.mpr fun j => leg_ae s j _
    apply integral_congr_ae
    filter_upwards [coeff_sum_ae c (fun j => leg s j (ψ j)),hx] with ω hω hxω
    apply congrArg phase
    change X ω = _
    rw [hω,Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [hxω j]
  rw [hright] at hlim
  exact hlim.congr hleft

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Spin
end
