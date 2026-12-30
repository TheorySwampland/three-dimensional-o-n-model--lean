module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Angle.Sharp
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet.Total.Slot
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin.Sequence
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.LocalTest.Holder

/-! The Markov property of the Euclidean law evaluates a plane insertion
between two heat intervals against an arbitrary left endpoint. The fourth
moments of the two factors allow removal of the cutoff. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level

open Critical Filter MeasureTheory NonGaussian
open Rigid.Special.Axis Rigid.Special.Axis.Margin Rigid.Special.Axis.Probe
open Rigid.Special.Axis.Margin.Sequence (timePull timePull_apply timePull_future project_timePull
  ambientMul_future)
open Recovery.Plane (space project planeSpace futureSpace Realization stationary)
open Recovery.Plane.Embedding (translation)
open Selection.Letter.Packet.Field.Annulus (move_add)
open Selection.Letter.Packet.Field.Annulus renaming move → sampleMove
open NonGaussian.Charge.Truncation (clip clip_eq continuous_clip abs_clip_le)
open Equator.Loop.Time
open scoped Topology InnerProductSpace ENNReal

variable {Q : FieldLaw 2} {M : MomentFamily 2} {hm : RepresentsMoments Q M}

private theorem paired_limit (u : space Q) {f g : Field 2 → ℝ} (hf : MemLp f 4 Q.toMeasure)
    (hg : MemLp g 4 Q.toMeasure) :
    Tendsto (fun n : ℕ => ∫ w, star (u.val w) * ((g w * clip ((n:ℝ)+1) (f w) : ℝ) : ℂ)
      ∂Q.toMeasure) atTop (𝓝 (∫ w, star (u.val w) * ((g w * f w : ℝ) : ℂ) ∂Q.toMeasure)) := by
  have : ENNReal.HolderTriple 4 4 2 := by
    norm_cast
    exact_mod_cast Selection.Reference.LocalTest.doubled 2
  have hG : MemLp (fun w => g w * f w) 2 Q.toMeasure := hg.mul hf
  have hd : Integrable (fun w => ‖u.val w‖ * ‖g w * f w‖) Q.toMeasure :=
    (Lp.memLp u.val).norm.integrable_mul hG.norm
  refine tendsto_integral_of_dominated_convergence _ (fun n => ?_) hd
    (fun n => .of_forall fun w => ?_) (.of_forall fun w => ?_)
  · exact (Lp.memLp u.val).star.aestronglyMeasurable.mul
      (Complex.continuous_ofReal.comp_aestronglyMeasurable (hg.aestronglyMeasurable.mul
        ((continuous_clip _).comp_aestronglyMeasurable hf.aestronglyMeasurable)))
  · rw [norm_mul,norm_star,Complex.norm_real,norm_mul,norm_mul]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (abs_clip_le (level_pos n).le _)
      (norm_nonneg _)) (norm_nonneg _)
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [level_top.eventually (eventually_ge_atTop |f w|)] with n hn
    rw [clip_eq hn]

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {t : ℕ → ℝ} {U : Ultrafilter ℕ} {V : Ultrafilter Light.Index}
    {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {π : ℕ → Ξ → SpinConfiguration 2} {G : Ξ → Field 2}
    {S : LatticeFamily} {z : Spacing → Spacing} {a : ℕ → Spacing}
    (r : Realization ρ ν.toMeasure Q π G (fun n => Recovery.Strong.Mesh.field S z (a n)))
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (ha : Vanishing a) (hl : Tendsto (fun n => law ν S z (a n)) atTop (𝓝 Q))
    (hn : Q.toMeasure ≠ Measure.dirac (0 : Field 2))
    (hu : (U : Filter ℕ) ≤ atTop) (hv : (V : Filter Light.Index) ≤ Light.mesh U)
    (ht : Tendsto t atTop atTop) (he : ∀ n, (a n).val = (Real.exp (t n))⁻¹)

local notation "C" => Margin.clock r hν hS ha hl hn hu hv ht he
local notation "R" => timePull hν hS ha hl

/-- A clipped trace in the gap reads the corresponding translated factor. -/
theorem read_between (u : space Q) (b : Mark hm) {c s d : ℝ} (hc : 0 < c) (hd : 0 < d)
    (heq : d+c = s) {v : Lp ℂ 2 Q.toMeasure} (hv' : v ∈ futureSpace Q) {g : Field 2 → ℝ}
    (hg : ⇑(R s v) =ᵐ[Q.toMeasure] fun w => (g w : ℂ)) {l : ℝ} (hl' : 0 < l) :
    ⟪u,C (c*Complex.I) (b.op hl' (C (d*Complex.I) (project Q v)))⟫_ℂ =
      ∫ w, star (u.val w) * ((g w * clip l (b.read (sampleMove (Pi.single 0 c) w)) : ℝ) : ℂ)
        ∂Q.toMeasure := by
  let B := trim Q b.measurable hl'
  let X := R d v
  let Y := B.ambientMul X
  have hy : Y ∈ futureSpace Q :=
    ambientMul_future hν hS ha hl hn B (timePull_future hν hS ha hl hd hv')
  have hP : C (c*Complex.I) (b.op hl' (C (d*Complex.I) (project Q v))) = project Q (R c Y) := by
    rw [clock_heat r hν hS ha hl hn hu hv ht he hc,clock_heat r hν hS ha hl hn hu hv ht he hd,
      project_timePull hν hS ha hl hn hc hy]
    unfold Y X
    rw [B.project_ambientMul,project_timePull hν hS ha hl hn hd hv']
    rfl
  rw [hP]
  change ⟪u,(planeSpace Q).orthogonalProjectionOnto _⟫_ℂ = _
  rw [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left,L2.inner_def]
  let h := (stationary hν hS ha hl (Pi.single 0 c)).quasiMeasurePreserving
  refine integral_congr_ae ?_
  filter_upwards [timePull_apply hν hS ha hl c Y,h.ae_eq_comp (B.ambientMul_apply X),
    h.ae_eq_comp (timePull_apply hν hS ha hl d v),timePull_apply hν hS ha hl s v,hg]
    with w hw hB hX hs hg'
  have hx : X (sampleMove (Pi.single 0 c) w) = (g w : ℂ) := by
    refine hX.trans ?_
    change v (sampleMove (Pi.single 0 d) (sampleMove (Pi.single 0 c) w)) = _
    rw [move_add,← Pi.single_add,heq]
    exact hs.symm.trans hg'
  have hy' : R c Y w = ((clip l (b.read (sampleMove (Pi.single 0 c) w)) : ℝ) : ℂ) * (g w : ℂ) :=
    hw.trans (hB.trans (congrArg (_ * ·) hx))
  rw [hy',RCLike.inner_apply,starRingEnd_apply,Complex.ofReal_mul]
  ring

/-- The same formula after removing the cutoff. -/
theorem paired_between (u : space Q) (b : Mark hm) {c s d : ℝ} (hc : 0 < c) (hd : 0 < d)
    (heq : d+c = s) {v : Lp ℂ 2 Q.toMeasure} (hv' : v ∈ futureSpace Q) {g : Field 2 → ℝ}
    (hg : ⇑(R s v) =ᵐ[Q.toMeasure] fun w => (g w : ℂ)) (hg' : MemLp g 4 Q.toMeasure)
    (hb : MemLp (fun w => b.read (sampleMove (Pi.single 0 c) w)) 4 Q.toMeasure)
    {F : space Q →L[ℂ] space Q}
    (hF : ∀ x, Tendsto (fun n => b.op (level_pos n) (C (d*Complex.I) x)) atTop (𝓝 (F x))) :
    ⟪u,C (c*Complex.I) (F (project Q v))⟫_ℂ =
      ∫ w, star (u.val w) * ((g w * b.read (sampleMove (Pi.single 0 c) w) : ℝ) : ℂ)
        ∂Q.toMeasure := by
  have hx := (tendsto_const_nhds (x := u)).inner (𝕜 := ℂ)
    (((C (c*Complex.I)).continuous.tendsto _).comp (hF (project Q v)))
  exact tendsto_nhds_unique (hx.congr fun n =>
    read_between r hν hS ha hl hn hu hv ht he u b hc hd heq hv' hg (level_pos n))
    (paired_limit u hb hg')

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level
