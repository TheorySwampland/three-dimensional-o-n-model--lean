module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Magnetic.Control
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Word.Product
import Mathlib.Analysis.Normed.Operator.Completeness
import Mathlib.MeasureTheory.Function.UniformIntegrable

/-! A single unbounded trace acts continuously after any positive heat interval. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Magnetic

open Critical Critical.Interaction Filter MeasureTheory NonGaussian
open Axis.Probe (Letter Traces)
open Planar.Recovery.Plane (space vacuum project vacuum_ae Realization)
open Planar.Recovery.Plane.Embedding (translation)
open Selection.Letter.Packet.Field.Annulus (move)
open Selection.Letter.Packet.Field.Plane (zeroRecord)
open NonGaussian.Charge.Truncation (clip clip_eq abs_clip abs_clip_le continuous_clip)
open Equator.Loop.Time
open scoped Topology InnerProductSpace

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
    {Q : FieldLaw 2} {M : MomentFamily 2} {hm : RepresentsMoments Q M}
    {n : ℕ} {T : Traces hm} {L : Fin n → Letter} {s : Fin n → ℝ} {u v : space Q}

open Axis.Probe (level_pos level_top)

def act (T : Traces hm) (b : Letter) (u : space Q) :=
  limUnder atTop fun n => T.op b (level_pos n) u

private theorem act_of_bound (T : Traces hm) (b : Letter) (u : space Q) {C : ℝ}
    (hC : ∀ n, ‖T.op b (level_pos n) u‖ ≤ C) :
    Tendsto (fun n => T.op b (level_pos n) u) atTop (𝓝 (act T b u)) := by
  let X := T.read b.color b.level b.point.2
  let f (n : ℕ) := T.op b (level_pos n) u
  let g (ω) := (X ω : ℂ) * u.val ω
  have ha : ∀ᵐ ω ∂Q.toMeasure, Tendsto (fun n => (f n).val ω) atTop (𝓝 (g ω)) := by
    filter_upwards [ae_all_iff.mpr fun n => op_apply T b (level_pos n) u] with ω hω
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [level_top.eventually (eventually_ge_atTop |X ω|)] with n hn
    change g ω = (T.op b (level_pos n) u).val ω
    rw [hω n,clip_eq hn]
  have hf (n : ℕ) := Lp.aestronglyMeasurable (f n).val
  have he (n : ℕ) : eLpNorm (f n).val 2 Q.toMeasure ≤ ENNReal.ofReal C := by
    rw [← Lp.eNorm_def,← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (hC n)
  have hm' := aestronglyMeasurable_of_tendsto_ae atTop hf ha
  have hg : MemLp g 2 Q.toMeasure :=
    (Lp.eLpNorm_le_of_ae_tendsto (.of_forall he) hf hm' ha).trans_lt ENNReal.ofReal_lt_top
  have hb : UnifIntegrable (fun n => ⇑(f n).val) 2 Q.toMeasure := by
    refine (unifIntegrable_const one_le_two (by simp) hg).ae_mono hf fun n => ?_
    filter_upwards [op_apply T b (level_pos n) u] with ω hω
    change ‖(T.op b (level_pos n) u).val ω‖ₑ ≤ ‖g ω‖ₑ
    rw [← ofReal_norm,← ofReal_norm,hω]
    apply ENNReal.ofReal_le_ofReal
    simp only [g,X,norm_mul,Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (abs_clip_le (level_pos n).le _) (norm_nonneg _)
  have hw := tendsto_Lp_finite_of_tendsto_ae one_le_two (by simp) hf hg hb ha
  have hz : Tendsto (fun n => (f n).val) atTop (𝓝 (hg.toLp g)) := by
    rw [tendsto_iff_dist_tendsto_zero]
    have hz := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hw
    rw [ENNReal.toReal_zero] at hz
    refine hz.congr fun n => ?_
    rw [Lp.dist_def]
    exact congrArg ENNReal.toReal (eLpNorm_congr_ae
      (EventuallyEq.rfl.sub hg.coeFn_toLp.symm))
  apply tendsto_nhds_limUnder
  refine ⟨_,((project Q).continuous.continuousAt.tendsto.comp hz).congr fun n => ?_⟩
  exact Submodule.orthogonalProjectionOnto_mem_subspace_eq_self (f n)

variable {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {π : ℕ → Ξ → SpinConfiguration 2} {G : Ξ → Field 2}
    {z : Spacing → Spacing} {a : ℕ → Spacing} {U : Ultrafilter ℕ}
    {V : Ultrafilter Light.Index} {t : ℕ → ℝ}
    (r : Realization ρ ν.toMeasure Q π G (fun n => Recovery.Strong.Mesh.field S z (a n)))
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (ha : Vanishing a) (hl : Tendsto (fun n => law ν S z (a n)) atTop (𝓝 Q))
    (hn : Q.toMeasure ≠ Measure.dirac (0 : Field 2))
    (hu : (U : Filter ℕ) ≤ atTop) (hv : (V : Filter Light.Index) ≤ Light.mesh U)
    (ht : Tendsto t atTop atTop) (he : ∀ n, (a n).val = (Real.exp (t n))⁻¹)
    (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν S p)

local notation "P" => fun d : ℝ => translation hν hS ha hl (Pi.single 0 d)

include r hn hu hv ht he hp hQ

theorem act_heat (T : Traces hm) (b : Letter) {d : ℝ} (hd : 0 < d) (u : space Q) :
    Tendsto (fun n => T.op b (level_pos n) (P d u)) atTop (𝓝 (act T b (P d u))) := by
  refine act_of_bound T b _ (C := Real.sqrt (Axis.Probe.rate Q b.plane d) * ‖u‖) fun n => ?_
  exact ((T.op b (level_pos n) * P d).le_opNorm u).trans (mul_le_mul_of_nonneg_right
    (heated_bound r hν hS ha hl hn hu hv ht he hp hQ T b hd _) (norm_nonneg _))

theorem act_map (T : Traces hm) (b : Letter) {d : ℝ} (hd : 0 < d) :
    ∃ A : space Q →L[ℂ] space Q, ∀ u, A u = act T b (P d u) := by
  let B (n) := T.op b (level_pos n) * P d
  have hb : Bornology.IsBounded (Set.range B) := by
    refine isBounded_iff_forall_norm_le.mpr ⟨Real.sqrt (Axis.Probe.rate Q b.plane d),?_⟩
    rintro _ ⟨n,rfl⟩
    exact heated_bound r hν hS ha hl hn hu hv ht he hp hQ T b hd (level_pos n)
  exact ⟨ContinuousLinearMap.ofTendstoOfBoundedRange (fun u => act T b (P d u)) B
    (tendsto_pi_nhds.mpr (act_heat r hν hS ha hl hn hu hv ht he hp hQ T b hd)) hb,fun _ => rfl⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Magnetic
