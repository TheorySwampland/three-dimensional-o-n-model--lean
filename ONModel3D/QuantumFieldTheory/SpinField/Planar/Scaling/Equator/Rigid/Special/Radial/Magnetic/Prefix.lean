module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Magnetic.Shift
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Magnetic.Action
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Adding an unbounded trace at the plane has a quantitative approximation by clipped multipliers. -/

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
open Selection.Letter.Packet.Field.Annulus (move_zero)

theorem reading_cons (T : Traces hm) (b : Letter) (L : Fin n → Letter) (s : Fin n → ℝ)
    (ω : Field 2) :
    reading T (Fin.cons b L) (Fin.cons 0 s) ω =
      (T.read b.color b.level b.point.2 ω : ℂ) * reading T L s ω := by
  simp only [reading,Fin.prod_univ_succ,Fin.cons_zero,Fin.cons_succ,Pi.single_zero,move_zero,
    Complex.ofReal_mul]

private theorem clip_error {c : ℝ} (hc : 0 < c) (x : ℝ) :
    |clip c x - x| ≤ (c⁻¹ ^ 8 * 2) * |x| ^ 9 := by
  by_cases h : |x| ≤ c
  · rw [clip_eq h,sub_self,abs_zero]
    positivity
  have h₁ : 1 ≤ c⁻¹ * |x| := (one_le_inv_mul₀ hc).mpr (le_of_not_ge h)
  calc
    _ ≤ |clip c x| + |x| := abs_sub _ _
    _ ≤ 2 * |x| := by rw [two_mul]; exact add_le_add (abs_clip_le hc.le _) le_rfl
    _ ≤ (c⁻¹ * |x|)^8 * (2 * |x|) := le_mul_of_one_le_left
      (by positivity) (one_le_pow₀ h₁)
    _ = _ := by ring

variable (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν S p)

include hν hS hp hQ

private theorem repeated (T : Traces hm) (b : Letter) (L : Fin n → Letter) (s : Fin n → ℝ)
    (k : ℕ) :
    MemLp (fun ω => (T.read b.color b.level b.point.2 ω : ℂ)^k * reading T L s ω)
      2 Q.toMeasure := by
  induction k generalizing n with
  | zero =>
    obtain ⟨a,ha,hl⟩ := hQ
    simp only [pow_zero,one_mul]
    exact reading_memLp hν hS ha hl hp ⟨a,ha,hl⟩ T L s
  | succ k ih =>
    simpa only [reading_cons,pow_succ,mul_assoc] using ih (Fin.cons b L) (Fin.cons 0 s)

private theorem prefix_bound (hu : Reads T L s u) (b : Letter)
    (hv : Reads T (Fin.cons b L) (Fin.cons 0 s) v) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ c (hc : 0 < c), ‖T.op b hc u - v‖ ≤ c⁻¹ ^ 8 * C := by
  have hZ := repeated hν hS hp hQ T b L s 9
  let Z := hZ.toLp _
  refine ⟨2 * ‖Z‖,by positivity,fun c hc => ?_⟩
  obtain ⟨a,ha,hl⟩ := hQ
  have hq : Q ∈ clusterLaws ν S p := ⟨a,ha,hl⟩
  have hX := reading_memLp hν hS ha hl hp hq T L s
  have hY := reading_memLp hν hS ha hl hp hq T (Fin.cons b L) (Fin.cons 0 s)
  let X := hX.toLp _
  let Y := hY.toLp _
  let B := T.observation b hc
  let D := c⁻¹ ^ 8 * 2
  rw [hu.unique (reads_project hX.coeFn_toLp),hv.unique (reads_project hY.coeFn_toLp)]
  change ‖B.multiplier (project Q X) - project Q Y‖ ≤ _
  rw [← B.project_ambientMul,← map_sub]
  refine (Submodule.norm_orthogonalProjectionOnto_apply_le _ _).trans ?_
  refine le_trans (b := ‖(D:ℂ) • Z‖) ?_ (le_of_eq ?_)
  case refine_2 =>
    rw [norm_smul,Complex.norm_real,Real.norm_of_nonneg (show 0 ≤ D by unfold D; positivity)]
    exact mul_assoc _ _ _
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [B.ambientMul_apply X,Lp.coeFn_sub (B.ambientMul X) Y,
    Lp.coeFn_smul (D:ℂ) Z,hX.coeFn_toLp,hY.coeFn_toLp,hZ.coeFn_toLp] with ω h₁ h₂ h₃ h₄ h₅ h₆
  rw [h₂,h₃,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,h₁]
  change ‖(clip c (T.read b.color b.level b.point.2 ω) : ℂ) * X ω - Y ω‖ ≤ ‖(D:ℂ) * Z ω‖
  rw [show X ω = _ from h₄,show Y ω = _ from h₅,show Z ω = _ from h₆,reading_cons,
    ← sub_mul,← Complex.ofReal_sub,norm_mul,norm_mul,norm_mul,norm_pow,
    Complex.norm_real,Complex.norm_real,Complex.norm_real,Real.norm_of_nonneg
      (show 0 ≤ D by unfold D; positivity),Real.norm_eq_abs,Real.norm_eq_abs,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (clip_error hc _) (norm_nonneg _)

theorem Reads.prefix (hu : Reads T L s u) (b : Letter) :
    Reads T (Fin.cons b L) (Fin.cons 0 s) (act T b u) ∧
      ∃ C : ℝ, 0 ≤ C ∧ ∀ c (hc : 0 < c), ‖T.op b hc u - act T b u‖ ≤ c⁻¹ ^ 8 * C := by
  obtain ⟨v,hv⟩ := reads_exists hν hS hp hQ T (Fin.cons b L) (Fin.cons 0 s)
  obtain ⟨C,hC,hb⟩ := prefix_bound hν hS hp hQ hu b hv
  have ht : Tendsto (fun n => T.op b (level_pos n) u) atTop (𝓝 v) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    have hz := ((tendsto_inv_atTop_zero.comp level_top).pow 8).mul_const C
    rw [zero_pow (by decide : 8 ≠ 0),zero_mul] at hz
    exact squeeze_zero (fun _ => norm_nonneg _) (fun n => hb _ (level_pos n)) hz
  have he : act T b u = v := ht.limUnder_eq
  rw [he]
  exact ⟨hv,C,hC,hb⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Magnetic
