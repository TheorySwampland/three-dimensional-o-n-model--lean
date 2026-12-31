module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Near.Reference.Partition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Near.Reference.Clip
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Near.Reference.Clip
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

public section

/-! Bounded trace perturbations of the physical vacuum and the
Gibbs tests for their differences. -/

namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Near.Reference

open Critical Critical.Interaction Filter MeasureTheory Real NonGaussian
open Planar.Recovery.Plane (space vacuum mirror_preserving)
open Planar.Recovery.Strong.Magnetic (info)
open Selection.Letter.Packet.Field.Plane (zeroMirror)
open Polar (Acts sweep_future)
open Dyson (reading sweep)
open UniqueCFT.Modular
open NormedSpace (normalize)
open scoped Topology

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : VonNeumannAlgebra H} {Q : FieldLaw 2} {j : space Q →ₗᵢ[ℂ] H}
    {Ω : H} {h : Cyclic M Ω} {h' : Cyclic M.commutant Ω}
    {ht : ∀ θ, MeasurePreserving (tiltField θ) Q.toMeasure Q.toMeasure}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {a : ℕ → Spacing}
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (ha : Vanishing a)
    (hl : Tendsto (fun n => law ν S z (a n)) atTop (𝓝 Q))
    (hn : Q.toMeasure ≠ Measure.dirac (0 : Field 2))
    (hΩ : j (Planar.Recovery.Plane.vacuum Q) = Ω) (ha' : AngleReach j (standard h h') ht)

include hν hS ha hl hn

omit [CompleteSpace H] in
theorem nonzero {x : Lp ℝ 2 Q.toMeasure}
    (he : MemLp (fun w => exp (x w)) 2 Q.toMeasure)
    (hf : AEStronglyMeasurable[info Planar.Recovery.Plane.future] (⇑x) Q.toMeasure) :
    j (expVector he) ≠ 0 := by
  have hm := mirror_preserving hν hS hl
  have hi : Integrable (fun w => exp (x (zeroMirror w)) * exp (x w)) Q.toMeasure :=
    (he.comp_measurePreserving hm).integrable_mul he
  have hp : 0 < ‖j (expVector he)‖^2 := by
    rw [j.norm_map,expVector,project_sq hν hS ha hl hn he (continuous_exp.comp_aestronglyMeasurable hf)]
    have he' : Function.support (fun w => exp (x (zeroMirror w)) * exp (x w)) = Set.univ :=
      Set.eq_univ_of_forall fun _ => (mul_pos (exp_pos _) (exp_pos _)).ne'
    rw [integral_pos_iff_support_of_nonneg (fun _ => (mul_pos (exp_pos _) (exp_pos _)).le) hi,he']
    simp
  intro h₀
  rw [h₀,norm_zero] at hp
  norm_num at hp

include hΩ ha'

theorem trace {X : Field 2 → ℝ} {c : ℝ} {B : H →L[ℂ] H}
    (hX : TraceAction M j c X) (hB : B ∈ M) (hb : Acts j X B)
    (he : MemLp (fun w => exp (sweep ht (Dyson.reading hX) w)) 2 Q.toMeasure) :
    let v := j (expVector he)
    let L := fun x => read B x - 2*log ‖v‖
    minor M Ω L ∧ Covers M Ω (normalize v) 1 L := by
  obtain ⟨_,_,_,hT,hc,hV,hA⟩ := Dyson.bounded_twist hX hΩ ha' he hB hb
  have hu : ‖Ω‖ = 1 := by rw [← hΩ,j.norm_map,Planar.Recovery.Plane.norm_vacuum]
  exact strong hT hu hc hV hA (nonzero hν hS ha hl hn he (sweep_future hX ht))

theorem tail {c : ℕ → ℝ} {X : ℕ → Field 2 → ℝ} {σ : ℝ} {x : Lp ℝ 2 Q.toMeasure}
    {B : ℕ → H →L[ℂ] H} (hX : ∀ n, TraceAction M j (c n) (X n))
    (hσ : 0 < σ) (hb : ∀ n, Tame Q.toMeasure rate σ (Dyson.reading (hX n)))
    (hx : Tendsto (fun n => Dyson.reading (hX n)) atTop (𝓝 x))
    (hB : ∀ n, B n ∈ M) (hg : ∀ n, Acts j (X n) (B n)) (r : ℝ) :
    ∀ᶠ m in atTop, ∀ᶠ n in atTop, minor M Ω (fun y => r * (read (B n) y - read (B m) y) - 1) := by
  filter_upwards [small_partition ht hX hσ hb hx r] with m hm
  filter_upwards [hm] with n hn'
  have hu := trace hν hS ha hl hn hΩ ha' (difference r (hX n) (hX m))
    (M.toStarSubalgebra.smul_mem (sub_mem (hB n) (hB m)) (r:ℂ))
    (difference_acts r (hX n) (hX m) (hg n) (hg m)) (diff_mem ht hX hσ hb r n m)
  intro y C hy hp
  change r * (read (B n) y - read (B m) y) - 1 ≤ _
  rw [← difference_read]
  exact (sub_le_sub_left hn' _).trans (hu.1 hy hp)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Near.Reference

/-! The change-of-reference inequality on the actual wedge for a
background whose angular reading is the limit of tame rays. -/

namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Near.Reference

open Critical Critical.Interaction Filter MeasureTheory Real NonGaussian
open Planar.Recovery.Plane (space vacuum mirror_preserving future)
open Planar.Recovery.Strong.Magnetic (info)
open Polar (Acts sweep_future tame_sweep sweep_continuous expVector_tendsto doubled_tame exponential)
open Dyson (reading sweep)
open UniqueCFT.Modular
open NormedSpace (normalize norm_normalize)
open scoped Topology InnerProductSpace

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : VonNeumannAlgebra H} {Q : FieldLaw 2} {j : space Q →ₗᵢ[ℂ] H}
    {Ω : H} {h : Cyclic M Ω} {h' : Cyclic M.commutant Ω}
    {ht : ∀ θ, MeasurePreserving (tiltField θ) Q.toMeasure Q.toMeasure}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {a : ℕ → Spacing}
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (ha : Vanishing a)
    (hl : Tendsto (fun n => law ν S z (a n)) atTop (𝓝 Q))
    (hn : Q.toMeasure ≠ Measure.dirac (0 : Field 2))
    (hΩ : j (Planar.Recovery.Plane.vacuum Q) = Ω) (ha' : AngleReach j (standard h h') ht)

include hν hS ha hl hn hΩ ha'

theorem bound {c : ℕ → ℝ} {X : ℕ → Field 2 → ℝ} {σ τ C D : ℝ} {x y u : Lp ℝ 2 Q.toMeasure}
    (hX : ∀ n, TraceAction M j (c n) (X n)) (hσ : 0 < σ)
    (hb : ∀ n, Tame Q.toMeasure rate σ (Dyson.reading (hX n)))
    (hx : Tendsto (fun n => Dyson.reading (hX n)) atTop (𝓝 x)) (hs : sweep ht x = y)
    (he : MemLp (fun w => exp (y w)) 2 Q.toMeasure) (he' : j (expVector he) ≠ 0)
    (hτ : 0 < τ) (hu : Tame Q.toMeasure rate τ u)
    (hf : AEStronglyMeasurable[info future] (⇑u) Q.toMeasure)
    (ho : Prepares M Ω (normalize (j (expVector (hu.exp_mem rate_pos hτ)))) C)
    (hp : Prepares M (normalize (j (expVector he))) (normalize (j (expVector (hu.exp_mem rate_pos hτ)))) D) :
    let ξ := j (expVector (hu.exp_mem rate_pos hτ))
    let η := j (expVector he)
    let d := exponential (mul_pos zero_lt_two hτ) (doubled_tame (mirror_preserving hν hS hl) hu)
    let L := 2*π*(⟪x,d⟫_ℝ / ‖ξ‖^2) - 2*log ‖η‖
    L ≤ price M Ω (normalize ξ) ∧ price M Ω (normalize ξ) ≤
      price M (normalize η) (normalize ξ) + L := by
  intro ξ η d L
  let Y := fun n => sweep ht (Dyson.reading (hX n))
  have htY : Tendsto Y atTop (𝓝 y) := ((sweep_continuous ht).tendsto' x y hs).comp hx
  have hY (n) : Tame Q.toMeasure rate (π*σ) (Y n) := tame_sweep ht (hb n)
  have hy : Tame Q.toMeasure rate (π*σ) y :=
    (Polar.tame_closed Q _).mem_of_tendsto htY (.of_forall hY)
  have hδ := mul_pos pi_pos hσ
  let e := fun n => (hY n).exp_mem rate_pos hδ
  let w := fun n => j (expVector (e n))
  have hw : Tendsto w atTop (𝓝 η) := expVector_tendsto hδ hY hy htY j
  have hw' (n) : w n ≠ 0 := nonzero hν hS ha hl hn (e n) (sweep_future (hX n) ht)
  have hv : ξ ≠ 0 := nonzero hν hS ha hl hn (hu.exp_mem rate_pos hτ) hf
  have h₀ : ‖Ω‖ = 1 := by rw [← hΩ,j.norm_map,Planar.Recovery.Plane.norm_vacuum]
  choose B hB _hsa _hbn hAct using fun n => (hX n).lower.operator
  have hr (n) := trace hν hS ha hl hn hΩ ha' (hX n) (hB n) (hAct n) (e n)
  refine clip_bound (F := 2*log ‖η‖) (v := 2*π*(⟪x,d⟫_ℝ / ‖ξ‖^2))
    (L := fun n => read (B n)) (z := fun n => normalize (w n))
    (A := fun n => 2*log ‖w n‖) h₀ (norm_normalize he') (norm_normalize hv) ho hp
    ((hw.norm.inv₀ (norm_ne_zero_iff.mpr he')).smul hw) (fun n => norm_normalize (hw' n))
    ((hw.norm.log (norm_ne_zero_iff.mpr he')).const_mul 2) (fun n => read_continuous _)
    ?_ (fun n => (hr n).1) (fun n => (hr n).2) (fun r _ =>
      tail hν hS ha hl hn hΩ ha' hX hσ hb hx hB hAct r)
  refine (((hx.inner (𝕜 := ℝ) (tendsto_const_nhds (x := d))).div_const (‖ξ‖^2)).const_mul
    (2*π)).congr fun n => ?_
  rw [read,Perturb.charge_normalize]
  exact congrArg (fun a : ℝ => 2*π*(a/‖ξ‖^2))
    (Acts.on_exp (hX n) hν hS ha hl hn (hAct n) hτ hu hf).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Near.Reference
end
