module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Near.Heat.Taylor
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Near.Generator.Physical
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Embedding.Local.Distance
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A tilted first moment determines the time energy of the
normalized state. No differentiability of the vector-valued field
under displacement is required. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Near.Heat

open Critical Filter MeasureTheory Real Set
open NonGaussian (betaChi)
open QFTInfra.Foundation (Point)
open scoped Topology InnerProductSpace
open Selection.Letter.Packet.Field.Annulus renaming move → shiftField
open Selection.Letter.Packet.Field.Plane (zeroMirror)
open MirrorCap.Shift (tick tick_time errorBound through dimension)
open Polar (doubled)
open Ward (atField)
open Planar.Recovery.Plane (space planeSpace project stationary mirror_preserving future)
open Planar.Recovery.Strong.Magnetic (info)
open Planar.Recovery.Plane.Embedding (translation pull)

variable {Q : FieldLaw 2} {c Δ A C s σ ρ D : ℝ}
    {X : Lp ℝ 2 Q.toMeasure} {F : Point 2 → ℝ}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {p : RealTest} {a : ℕ → Spacing}
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (ha : Vanishing a)
    (hl : Tendsto (fun n => law ν S (probeUnit ν S p) (a n)) atTop (𝓝 Q))
    (hn : Q.toMeasure ≠ Measure.dirac (0 : Field 2))

local notation "heatMap" => translation hν hS ha hl
local notation "stepLaw" => (fun s => stationary hν hS ha hl (tick s))

private theorem scale_norm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (L : E →L[ℂ] E) (y : E) :
    ‖L (((‖y‖⁻¹ : ℝ) : ℂ) • y) - ((‖y‖⁻¹ : ℝ) : ℂ) • y‖ = ‖y‖⁻¹ * ‖L y - y‖ := by
  rw [map_smul,← smul_sub,norm_smul,Complex.norm_real,Real.norm_of_nonneg (by positivity)]

private theorem scale_inner {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (L : E →L[ℂ] E) (y : E) :
    (⟪((‖y‖⁻¹ : ℝ) : ℂ) • y,L (((‖y‖⁻¹ : ℝ) : ℂ) • y)⟫_ℂ).re =
      (⟪y,L y⟫_ℂ).re / ‖y‖^2 := by
  rw [map_smul,inner_smul_left,inner_smul_right,Complex.conj_ofReal,
    Complex.re_ofReal_mul,Complex.re_ofReal_mul,← mul_assoc,← sq,inv_pow,div_eq_inv_mul]

include hn in
theorem distance (hσ : 0 < σ) (hρ : 0 < ρ) (hs : s ∈ Ioc (0:ℝ) 1)
    (h : Tame Q.toMeasure rate σ X)
    (hd : Tame Q.toMeasure rate (ρ*s) (fun w => translate X s w - X w))
    (hf : AEStronglyMeasurable[info future] X Q.toMeasure)
    (hx : MemLp (fun w => exp (X w)) 2 Q.toMeasure) :
    ‖heatMap (tick s) (fieldSource hx) - fieldSource hx‖ ≤
      (‖expVector hx‖⁻¹ * √(errorBound σ ρ 1 2)) * s := by
  let W := lift hx
  have hv := stationary hν hS ha hl (tick s)
  have hw : ⇑(pull hv W) =ᵐ[Q.toMeasure] fun w => (exp (translate X s w) : ℂ) :=
    (Lp.coeFn_compMeasurePreserving W hv).trans
      (hv.quasiMeasurePreserving.ae_eq_comp (lift_ae hx))
  have he := Planar.Recovery.Plane.Embedding.Local.cost hw (lift_ae hx)
  rw [dist_eq_norm] at he
  have hk := Real.le_sqrt_of_sq_le (he.trans_le (wave_bound hσ hρ hs.1 h hv hd))
  rw [Real.sqrt_mul' _ (sq_nonneg s),Real.sqrt_sq hs.1.le] at hk
  rw [fieldSource,scale_norm,mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [expVector,through hν hS ha hl hn (show 0 ≤ tick s 0 by rw [tick_time]; exact hs.1.le)
    (lift_future hx (continuous_exp.comp_aestronglyMeasurable hf)),← map_sub]
  exact ((planeSpace Q).norm_orthogonalProjectionOnto_apply_le _).trans hk

include hn in
theorem scalar (hs : 0 ≤ s) (hf : AEStronglyMeasurable[info future] X Q.toMeasure)
    (hx : MemLp (fun w => exp (X w)) 2 Q.toMeasure) :
    (⟪expVector hx,heatMap (tick s) (expVector hx)⟫_ℂ).re = overlapPair X s := by
  have h := lift_future hx (continuous_exp.comp_aestronglyMeasurable hf)
  have hv := stationary hν hS ha hl (tick s)
  have hz := mirror_preserving hν hS hl
  have he : ⇑(pull hv (lift hx)) =ᵐ[Q.toMeasure] fun w => (exp (translate X s w) : ℂ) :=
    (Lp.coeFn_compMeasurePreserving _ hv).trans
      (hv.quasiMeasurePreserving.ae_eq_comp (lift_ae hx))
  have he' : ⇑(pull hz (lift hx)) =ᵐ[Q.toMeasure] fun w => (exp (X (zeroMirror w)) : ℂ) :=
    (Lp.coeFn_compMeasurePreserving _ hz).trans
      (hz.quasiMeasurePreserving.ae_eq_comp (lift_ae hx))
  have hi : ⟪expVector hx,heatMap (tick s) (expVector hx)⟫_ℂ =
      ⟪pull hz (lift hx),pull hv (lift hx)⟫_ℂ :=
    (Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left (expVector hx) _).trans
      (Sphere.translated_inner hν hS ha hl hn h h (by rw [tick_time]; exact hs))
  rw [hi,L2.inner_def]
  refine (integral_re (L2.integrable_inner (𝕜 := ℂ) (pull hz (lift hx)) (pull hv (lift hx)))).symm.trans (integral_congr_ae ?_)
  filter_upwards [he,he'] with w hw hw'
  rw [hw,hw',weightPair,exp_add]
  simp [-Complex.ofReal_exp]

include hn in
theorem result {hu : Stress.UnitCovariance (Q.map fun w => c • w) Δ}
    (hΔ : Δ ∈ Ioo (0:ℝ) 1) (hr : FirstZero.RegularLaw (Q.map fun w => c • w))
    (hA : 0 < A) (hC : 0 < C) (h : Smooth (3-Δ) A C F)
    (hX : DensityReads hu (future.indicator F) X)
    (hd : HasDerivWithinAt (fun s => atField (doubled (mirror_preserving hν hS hl) X)
      (difference X (stepLaw) s)) (-D) (Ici 0) 0) :
    Generator.Heat hν hS ha hl (vector hu F) D := by
  have hf := hX.measurable_future (dimension hΔ) h.upper
  have hx := hX.exp_mem hΔ hr h.upper hA
  obtain ⟨σ,hσ,ht⟩ := (Ward.Positive.upper (dimension hΔ) h.upper hX).tame hr
  obtain ⟨ρ,hρ,hb⟩ := change hr hΔ hA hC h hX
  have h₁ := hX.one_le hν hS ha hl hn hΔ hr h.upper hx
  have hp := zero_lt_one.trans_le h₁
  have hz : ‖expVector hx‖^2 = overlapPair X 0 := by
    rw [expVector,project_sq hν hS ha hl hn hx (continuous_exp.comp_aestronglyMeasurable hf)]
    refine integral_congr_ae (.of_forall fun w => ?_)
    change exp (X (zeroMirror w)) * exp (X w) = exp (weightPair X 0 w)
    rw [weightPair,translate_zero,exp_add,mul_comm]
  rw [vector_eq (dimension hΔ) hX hx]
  refine ⟨⟨_,fun s hs => distance hν hS ha hl hn hσ hρ hs ht (hb s hs (stepLaw s)) hf hx⟩,?_⟩
  have he := (derivative (mirror_preserving hν hS hl) (stepLaw) hσ hρ ht
    (fun s hs => hb s hs (stepLaw s)) hd).div_const (overlapPair X 0)
  have hpos := (sq_pos_of_pos hp).trans_eq hz
  rw [mul_div_cancel_left₀ _ hpos.ne'] at he
  refine he.congr_of_mem (fun s hs => ?_) self_mem_Ici
  by_cases hs' : s = 0
  · rw [hs',ite_eq_left rfl,fieldSource_norm hx hp,one_pow,div_self hpos.ne']
  rw [ite_eq_right hs',fieldSource,scale_inner,scalar hν hS ha hl hn hs hf hx,hz]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Near.Heat
