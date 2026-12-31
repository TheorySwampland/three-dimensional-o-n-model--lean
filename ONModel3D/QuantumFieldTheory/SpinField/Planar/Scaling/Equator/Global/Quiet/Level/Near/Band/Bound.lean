module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Near.Band.Estimate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Near.Tilt.Result
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Polar.Half
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Prepare.Half.Abstract
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Prepare.Spherical
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

/-! Evaluate the linear term of the reference comparison as a
single ray expectation under the perturbed field. The reference
normalization is the full spherical free energy. -/

namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Near.Band

open Critical Critical.Interaction Filter MeasureTheory Real NonGaussian Set
open Planar.Recovery.Plane (space future project mirror_preserving)
open Planar.Recovery.Strong.Magnetic (info)
open Selection.Letter.Packet.Field.Plane (zeroMirror)
open Sphere (free whole half)
open Polar (doubled doubled_ae)
open NormedSpace (normalize)
open scoped InnerProductSpace Topology

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {Q P : FieldLaw 2} {J : space Q →ₗᵢ[ℂ] H}
    {c Δ T : ℝ} {v : Lp ℝ 2 Q.toMeasure}

def flux (Q : FieldLaw 2) (v x : Field 2 → ℝ) :=
  ∫ w, x w ∂Q.toMeasure.tilted (fun w => v (zeroMirror w) + v w)

theorem source_normalize (J : space Q →ₗᵢ[ℂ] H)
    (hv : MemLp (fun w => exp (v w)) 2 Q.toMeasure) :
    J (fieldSource hv) = normalize (J (expVector hv)) := by
  rw [fieldSource,map_smul,Complex.coe_smul,NormedSpace.normalize,J.norm_map]

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {a : ℕ → Spacing}
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (ha : Vanishing a)
    (hl : Tendsto (fun n => law ν S z (a n)) atTop (𝓝 Q))
    (hn : Q.toMeasure ≠ Measure.dirac (0 : Field 2))

include hν hS ha hl hn

theorem flux_reading (J : space Q →ₗᵢ[ℂ] H)
    (hv : MemLp (fun w => exp (v w)) 2 Q.toMeasure)
    (hf : AEStronglyMeasurable[info future] (⇑v) Q.toMeasure)
    {D : Lp ℝ 2 Q.toMeasure}
    (hd : ⇑D =ᵐ[Q.toMeasure] fun w => exp (doubled (mirror_preserving hν hS hl) v w))
    (T : ℝ) (x : Lp ℝ 2 Q.toMeasure) :
    ⟪T • x,D⟫_ℝ / ‖J (expVector hv)‖^2 = T * flux Q v x := by
  have he : ‖J (expVector hv)‖^2 =
      ∫ w, exp (v (zeroMirror w)+v w) ∂Q.toMeasure := by
    rw [J.norm_map,expVector,project_sq hν hS ha hl hn hv
      (continuous_exp.comp_aestronglyMeasurable hf)]
    exact integral_congr_ae (.of_forall fun w => (exp_add _ _).symm)
  rw [he,real_inner_smul_left,mul_div_assoc,L2.inner_def,flux,integral_tilted,← integral_div]
  refine congrArg (T * ·) (integral_congr_ae ?_)
  filter_upwards [hd,doubled_ae (mirror_preserving hν hS hl) v] with w hw hw'
  rw [Real.inner_apply,hw,hw',add_comm (v w),smul_eq_mul]
  ring

variable (u : Stress.UnitCovariance (Q.map fun w => c • w) Δ)
    (hr : FirstZero.RegularLaw (Q.map fun w => c • w)) (hΔ : Δ ∈ Ioo (0:ℝ) (3/2))

include hr hΔ in
theorem background (J : space Q →ₗᵢ[ℂ] H)
    (hP : P.toMeasure = Q.toMeasure.tilted (fun w => T * whole u w))
    (he : MemLp (fun w => exp ((T • half u : Lp ℝ 2 Q.toMeasure) w)) 2 Q.toMeasure) :
    Tilt.Law J P (T • half u : Lp ℝ 2 Q.toMeasure) ∧
    J (expVector he) ≠ 0 ∧ 2 * log ‖J (expVector he)‖ = free u T := by
  let y := (T • half u : Lp ℝ 2 Q.toMeasure)
  have hy : ⇑y =ᵐ[Q.toMeasure] fun w => T * half u w := Lp.coeFn_smul T (half u)
  have hp : expVector he = Sphere.prepared u hr hΔ T := by
    refine congrArg (project Q) (Lp.ext ?_)
    filter_upwards [lift_ae he,Sphere.wave_ae u hr hΔ T,hy] with w hw hw' hw''
    change (lift he) w = _
    rw [hw,hw']
    exact congrArg (fun r => (exp r : ℂ)) hw''
  have hnorm : ‖J (expVector he)‖ = exp (free u T / 2) := by
    rw [J.norm_map,hp,Sphere.norm_prepared u hr hΔ hν hS ha hl hn T]
  have hne := norm_ne_zero_iff.mp (hnorm.trans_ne (exp_pos _).ne')
  refine ⟨Tilt.of_tilt hν hS ha hl hn he (Lp.stronglyMeasurable _).measurable ?_ hne ?_,hne,?_⟩
  · exact ((Sphere.half_future u hΔ).const_mul T).congr hy.symm
  · refine hP.trans (tilted_congr ?_)
    filter_upwards [hy,(mirror_preserving hν hS hl).quasiMeasurePreserving.ae_eq_comp hy]
      with w hw hw'
    change T * whole u w = y (zeroMirror w) + y w
    change y (zeroMirror w) = T * half u (zeroMirror w) at hw'
    rw [whole,hw',hw,mul_add,add_comm]
  rw [hnorm,log_exp]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Near.Band

/-! Comparison of relative entropy against the vacuum with
the perturbed trace on the actual magnetic half plane. -/

namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Near.Band

open Critical Critical.Interaction Filter MeasureTheory Real NonGaussian Set
open Planar.Recovery.Plane (space future mirror_preserving)
open Planar.Recovery.Strong.Magnetic (info)
open Selection.Letter.Packet.Field.Plane (zeroMirror)
open Sphere (free whole half)
open Polar (doubled doubled_tame exponential exponential_ae)
open NormedSpace (normalize)
open UniqueCFT.Modular
open UniqueCFT.Entropy.PulseWord.Algebra (Approximable)
open QFTInfra.Foundation (Point)
open scoped Topology InnerProductSpace

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Q P : FieldLaw 2} {J : space Q →ₗᵢ[ℂ] H}
    {M : VonNeumannAlgebra H} {Ω : H} {h : Cyclic M Ω} {h' : Cyclic M.commutant Ω}
    {Δ T A s σ δ D t B τ : ℝ} {X Y v x : Lp ℝ 2 Q.toMeasure} {Z : ℕ → Lp ℝ 2 Q.toMeasure}
    {F G W : Point 2 → ℝ} {m : MomentFamily 2} {hm : RepresentsMoments Q m}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
    {z : Spacing → Spacing} {a : ℕ → Spacing}
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (ha : Vanishing a)
    (hl : Tendsto (fun n => law ν S z (a n)) atTop (𝓝 Q))
    (hn : Q.toMeasure ≠ Measure.dirac (0 : Field 2))
    (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν S p) (hd : Scales Q Δ)
    (hc : Stress.ConformalLaw (Rigid.normalizedLaw Q) Δ)

local notation "u₀" => And.left (And.right (Sphere.calibrate hν hS hp hQ hd))
local notation "c₀" => (√(Rigid.line Q 1))⁻¹
local notation "ht₀" => tilt_preserving hν hS hp hQ

include ha hl hn hc in
theorem bound
    (hΩ : J (Planar.Recovery.Plane.vacuum Q) = Ω) (hΩ' : ‖Ω‖ ≤ 1)
    (hangle : AngleReach J (standard h h') ht₀)
    (hact : Fan.Acts M J hm c₀) (hM : Approximable M)
    (hZ : ∀ n, RayAction M J (Z n)) (hτ : 0 < τ)
    (hb : ∀ n, Tame Q.toMeasure rate τ (Z n)) (hlx : Tendsto Z atTop (𝓝 x))
    (hs : Dyson.sweep ht₀ x = half u₀)
    (hP : P.toMeasure = Q.toMeasure.tilted (fun w => T * whole u₀ w))
    (hest : Estimate P hm c₀ Δ A s σ δ)
    (hT : 0 < T) (hA : 0 < A) (hfit : 2*A ≤ T) (hσ : 0 < σ)
    (hD : 1 ≤ D) (hD' : π*(2*(2*σ)) ≤ D)
    (ht : 0 < t) (ht' : t ≤ 1) (hk : 2^2 * (2*(δ*π)^2) < t^30/12)
    (hf : Upper (3-Δ) A F) (hg : Upper (3-Δ) A G)
    (hF : Confined s F) (hG : Confined s G)
    (hx : DensityReads u₀ (future.indicator F) X)
    (hy : DensityReads u₀ (future.indicator G) Y)
    (hW : Upper (3-Δ) B W) (hB : 1 ≤ B)
    (hv : DensityReads u₀ (future.indicator W) v)
    (he : MemLp (fun w => exp (v w)) 2 Q.toMeasure)
    (heq : T • half u₀ + (X-Y) = v) :
    |Reference.price M Ω (J (fieldSource he)) -
      (2*π*(T * flux Q v x) - free u₀ T)| ≤ Tilt.error D t := by
  have hΔ := prepare_dimension hν hS hp hQ hd
  have hh := Sphere.calibrate hν hS hp hQ hd
  have hz := mirror_preserving hν hS hl
  have hB' := zero_lt_one.trans_le hB
  have hD₀ := zero_lt_one.trans_le hD
  have hπ := prepareScale_pos Δ
  have h₀ := spherical_reads u₀ hh.1 hT.le
  have h₁ := h₀.control hΔ hh.2.2 (Upper.spherical _ hT.le) hT
  have h₂ := h₁.exp_mem rate_pos (mul_pos hT hπ)
  obtain ⟨hL,hne,hlog⟩ := background hν hS ha hl hn u₀ hh.2.2 hh.1 J hP h₂
  let r := correction P (X-Y)
  let u := Tilt.translate (X-Y) r
  obtain ⟨hu,huf,hut,hc',hsec⟩ := hest.control hν hS hp hQ hΔ hA hact hh.2.2 hf hg hF hG
    hx hy (mul_pos hT hπ) h₁ hσ hD'
  have hw := Tilt.one_le_wave hL hne hu huf hD₀ hut hc'
  have hpert := perturbation hν hS hp hQ hd hz hc hP hT.le hA hest hf hg hF hG
    hx hy zero_le_two hfit hk
  obtain ⟨hi,hd'⟩ := Tilt.centered_distance hD₀ hut hc' ht ht' hpert.2
  have hshift : ∀ᵐ w ∂Q.toMeasure, (T • half u₀ : Lp ℝ 2 Q.toMeasure) w + u w = r + v w := by
    filter_upwards [Tilt.translate_ae (X-Y) r,Lp.coeFn_add (T • half u₀) (X-Y)] with w hw hw'
    unfold u
    rw [hw,← heq,hw',Pi.add_apply]
    ring
  have hvt := hv.control hΔ hh.2.2 hW hB'
  have hvf := hv.measurable_future hh.1 hW
  have ho := hv.prepares_half hν hS hp hQ hn hΔ hh.2.2 hΩ' hΩ hangle hact hW hB he
  rw [source_normalize] at ho ⊢
  obtain ⟨κ,b,L,hb',hκ,htL,hlL⟩ := Polar.trace_sequence hτ hb hlx hZ T
  have hr : Dyson.sweep ht₀ (T • x) = T • half u₀ := by rw [Polar.sweep_smul,hs]
  have hh' := Tilt.result hν hS ha hl hn hL hne hb' hκ htL hlL hr hΩ hangle hM
    (mul_pos hB' hπ) hvt hvf ho hD ht ht' hu huf hshift hw hut hsec hi hd'
  have he' := exponential_ae (mul_pos zero_lt_two (mul_pos hB' hπ)) (doubled_tame hz hvt)
  rw [← flux_reading hν hS ha hl hn J he hvf he' T x,← hlog]
  exact hh'

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Near.Band
end
