module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Contact.Exterior
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Contact.Record.Sequence
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Exterior
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Law
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Project
import ONModel3D.StatisticalMechanics.PhaseDiagram.Surface
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The sum of the translates of a reading over a large block of cells
reads only spins near the faces of the block, up to moments of order one.
So the covariances with the reading at the centre and those of the
conditional expectations have the same sum over a large block. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Contact

open MeasureTheory ProbabilityTheory StatisticalMechanics NonGaussian Reference
open Meet.Reading (Hilbert)
open Stress.Fixed.Gap.Report (Test)
open Recovery.Layer.Band (domain)
open Recovery.Letter (Sensor Word)
open Spin (joint)
open Real (exp)
open scoped Classical ENNReal ProbabilityTheory RealInnerProductSpace
local notation "Ω" => SpinConfiguration 2
open Filter Finset
open Letter.Packet.Field (Model)
open Meet.Restart (Layer.translate)
open Stress.Fixed.Construction.Mesh.Root
open Stress.Fixed.Construction.Mesh.Root.Block (region index)
open StatisticalMechanics.PhaseDiagram.Pressure (box_mem_iff)
open scoped Topology

variable {ν : ProbabilityMeasure Ω}

theorem center_node (L : ℕ) (e : Site) : Block.center 0 L e = node (2*L+1) 0 e := by
  funext j
  simp [Block.center,Block.width,node]

/-- The faces of the block are far from the origin. -/
private theorem shell_away {L R : ℕ} (hR : 27 ≤ R) {σ τ : Ω}
    (h : ∀ x ∉ region 0 L (domain (R-6)), σ x = τ x) :
    shell L (fun _ => -(R:ℤ)) (fun _ => (R:ℤ)) σ = shell L (fun _ => -(R:ℤ)) (fun _ => (R:ℤ)) τ := by
  refine shell_depends L _ _ fun x hx => h x fun hh => ?_
  obtain ⟨j,hj⟩ := hx
  have h₁ := (box_mem_iff _ _).mp (Critical.Cut.box_subset (Nat.sub_le (R-6) 4) (Block.mem_region.mp hh)) j
  have hi : index 0 L x j = (x j + L)/(2*L+1) := by simp [Block.index,Block.width]
  have hw : (0:ℤ) < 2*L+1 := by positivity
  have h₂ := Int.ediv_mul_le (x j + L) hw.ne'
  have h₃ := Int.lt_ediv_add_one_mul_self (x j + L) hw
  rw [← hi] at h₂ h₃
  have hR' : ((R-6 : ℕ):ℤ) = R-6 := by omega
  rw [hR'] at h₁
  have hL : (0:ℤ) ≤ L := Int.natCast_nonneg L
  have e₁ := mul_le_mul_of_nonneg_right h₁.1 hw.le
  have e₂ := mul_le_mul_of_nonneg_right h₁.2 hw.le
  rcases hj with hj | hj
  · have := (abs_le.mp hj).2
    nlinarith only [this,e₁,h₂,hL]
  · have := (abs_le.mp hj).1
    nlinarith only [this,e₂,h₃,hL]

private theorem norm_shift (hν : IsFreeBoundaryState betaChi ν) {F : Ω → ℝ} (hF : Measurable F) (a : Site) (k : ℕ) :
    lpNorm (fun σ => F (StatisticalMechanics.shift a σ)) k ν.toMeasure = lpNorm F k ν.toMeasure := by
  rw [← toReal_eLpNorm,← toReal_eLpNorm]
  exact congrArg ENNReal.toReal (eLpNorm_comp_measurePreserving hF.aestronglyMeasurable
    ((Threshold.state_of_free hν).stationary a))

/-- One cell width. The number η bounds the inverse size times the norms of the error. -/
theorem block_sum (hν : IsFreeBoundaryState betaChi ν) {A : Type} [Fintype A] [MeasurableSpace A]
    [MeasurableSingletonClass A] [Nonempty A] {L R : ℕ} {p : Letters A} {P : Sensor A 0 L} {κ δ c C₁ N : ℝ}
    (h : Reported ν p P κ δ) (hh : Homogeneous p) (hR : 27 ≤ R) (hN : 1 ≤ N) {D B η : ℝ} (hB : 0 ≤ B)
    (hD : 0 < D) (hDB : B ≤ D) (hDη : (1+N)*(1+B)^2*2 ≤ η*D)
    (hE : ∀ k ∈ ({2,4} : Finset ℕ), lpNorm (fun σ => (∑ u ∈ cells (fun _ => -(R:ℤ)) (fun _ => (R:ℤ)),
      reading L (StatisticalMechanics.shift (node (2*L+1) 0 u) σ)) -
        shell L (fun _ => -(R:ℤ)) (fun _ => (R:ℤ)) σ) k ν.toMeasure ≤ B)
    (hEm : Measurable fun σ => (∑ u ∈ cells (fun _ => -(R:ℤ)) (fun _ => (R:ℤ)),
      reading L (StatisticalMechanics.shift (node (2*L+1) 0 u) σ)) -
        shell L (fun _ => -(R:ℤ)) (fun _ => (R:ℤ)) σ)
    (hEb : ∃ b, ∀ σ, |(∑ u ∈ cells (fun _ => -(R:ℤ)) (fun _ => (R:ℤ)),
      reading L (StatisticalMechanics.shift (node (2*L+1) 0 u) σ)) -
        shell L (fun _ => -(R:ℤ)) (fun _ => (R:ℤ)) σ| ≤ b)
    (hU₄ : (∫ σ, |unitary ν L D σ|^4 ∂ν.toMeasure) ≤ N)
    (hout : ∀ {G : Ω → ℝ} {n : ℕ} {b M' : ℝ}, 5+16 ≤ n → 1 ≤ M' → Test G b →
      (∀ σ τ : Ω, (∀ x ∉ region 0 L (domain n), σ x = τ x) → G σ = G τ) →
      (∫ σ, |G σ|^4 ∂ν.toMeasure) ≤ M' →
      |(∫ σ, unitary ν L D σ * G σ ∂ν.toMeasure) -
        ⟪h.vector fun _ => unitary ν L D,h.vector fun _ => G⟫| ≤ C₁*M'*exp (-(c*n))) :
    |∑ e ∈ box R, ((∫ σ, unitary ν L D σ * unitary ν L D (StatisticalMechanics.shift (node (2*L+1) 0 e) σ)
      ∂ν.toMeasure) - ⟪h.vector fun _ => unitary ν L D,
        Layer.translate hh e (h.vector fun _ => unitary ν L D)⟫)| ≤
      C₁*(2*((2*R+1)^3*N))^4*exp (-(c*(R-6 : ℕ))) + η := by
  let U := unitary ν L D
  let μ := ν.toMeasure
  let S := box R
  let a := ∫ τ, reading L τ ∂μ
  let Sh : Ω → ℝ := shell L (fun _ => -(R:ℤ)) (fun _ => (R:ℤ))
  let E : Ω → ℝ := fun σ => (∑ u ∈ S, reading L (StatisticalMechanics.shift (node (2*L+1) 0 u) σ)) - Sh σ
  let G : Ω → ℝ := fun σ => D⁻¹*(Sh σ - S.card*a)
  let Y (e : Site) : Ω → ℝ := fun σ => U (StatisticalMechanics.shift (node (2*L+1) 0 e) σ)
  have hU := supported_unitary ν L D
  obtain ⟨BU,hBU⟩ := hU.bounded
  have hr := supported_reading L
  obtain ⟨Br,hBr⟩ := hr.bounded
  obtain ⟨BE,hBE⟩ := hEb
  have hYm (e : Site) : Measurable (Y e) := hU.measurable.comp (continuous_shift _).measurable
  have hYb (e : Site) (σ : Ω) : |Y e σ| ≤ BU := hBU _
  have he (σ : Ω) : ∑ e ∈ S, Y e σ = G σ + D⁻¹*E σ := by
    simp only [Y,U,unitary,centred,← mul_sum,sum_sub_distrib,sum_const,nsmul_eq_mul,G,E]
    ring
  have hShm : Measurable Sh := by
    have h₁ : Sh = fun σ => (∑ u ∈ S, reading L (StatisticalMechanics.shift (node (2*L+1) 0 u) σ)) - E σ :=
      funext fun σ => by simp only [E]; ring
    rw [h₁]
    exact (Finset.measurable_sum _ fun u _ => hr.measurable.comp (continuous_shift _).measurable).sub hEm
  have hGm : Measurable G := (hShm.sub_const _).const_mul _
  have hGb (σ : Ω) : |G σ| ≤ S.card*BU + D⁻¹*BE := by
    have h₁ : G σ = ∑ e ∈ S, Y e σ - D⁻¹*E σ := by rw [he]; ring
    rw [h₁]
    refine (abs_sub _ _).trans (add_le_add ?_ ?_)
    · refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun e _ => hYb e σ).trans_eq ?_)
      rw [sum_const,nsmul_eq_mul]
    · rw [abs_mul,abs_of_pos (inv_pos.mpr hD)]
      exact mul_le_mul_of_nonneg_left (hBE σ) (inv_pos.mpr hD).le
  have hbd {f : Ω → ℝ} {b : ℝ} (hf : Measurable f) (hb : ∀ σ, |f σ| ≤ b) (k : ℝ≥0∞) : MemLp f k μ :=
    MemLp.of_bound hf.aestronglyMeasurable b (.of_forall hb)
  have hint {f g : Ω → ℝ} {b b' : ℝ} (hf : Measurable f) (hb : ∀ σ, |f σ| ≤ b) (hg : Measurable g)
      (hb' : ∀ σ, |g σ| ≤ b') : Integrable (fun σ => f σ * g σ) μ :=
    MemLp.integrable_mul (p := 2) (q := 2) (hbd hf hb 2) (hbd hg hb' 2)
  have hc : (S.card:ℝ) = (2*R+1)^3 := by
    rw [StatisticalMechanics.PhaseDiagram.Pressure.box_card]
    push_cast
    ring
  have hc₁ : (1:ℝ) ≤ S.card := by
    rw [hc]
    exact one_le_pow₀ (by linarith only [Nat.cast_nonneg (α := ℝ) R])
  have hn₄ : lpNorm U 4 μ ≤ N := by
    have h₁ := lpNorm_power hU.measurable.aestronglyMeasurable (μ := μ) (k := 4) (by norm_num)
    by_contra! h₂
    have h₃ : lpNorm U 4 μ ≤ lpNorm U 4 μ ^ 4 := le_self_pow₀ (hN.trans h₂.le) (by norm_num)
    have h₄ : lpNorm U (4:ℕ) μ ^ 4 ≤ N := h₁.trans_le hU₄
    exact absurd (h₃.trans h₄) (not_le.mpr h₂)
  have hG₄ : (∫ σ, |G σ|^4 ∂μ) ≤ (2*((2*R+1)^3*N))^4 := by
    have h₁ := lpNorm_power hGm.aestronglyMeasurable (μ := μ) (k := 4) (by norm_num)
    rw [← h₁]
    refine pow_le_pow_left₀ lpNorm_nonneg ?_ 4
    have h₂ : G = (∑ e ∈ S, Y e) - fun σ => D⁻¹*E σ := by
      funext σ
      rw [Pi.sub_apply,Finset.sum_apply,he]
      ring
    have h₃ : lpNorm (∑ e ∈ S, Y e) (4:ℕ) μ ≤ S.card*N := by
      refine (lpNorm_sum_le (fun e _ => hbd (hYm e) (hYb e) _) (by norm_num)).trans ?_
      refine (sum_le_sum fun e _ => ((norm_shift hν hU.measurable (node (2*L+1) 0 e) 4).trans_le hn₄)).trans_eq ?_
      rw [sum_const,nsmul_eq_mul]
    have h₄ : lpNorm (fun σ => D⁻¹*E σ) (4:ℕ) μ ≤ 1 := by
      have h₅ : lpNorm (fun σ => D⁻¹*E σ) (4:ℕ) μ = D⁻¹*lpNorm E (4:ℕ) μ := by
        have := lpNorm_const_smul (D⁻¹) (f := E) (p := (4:ℕ)) (μ := μ)
        rw [Real.nnNorm_of_nonneg (inv_pos.mpr hD).le] at this
        exact this
      rw [h₅,inv_mul_le_iff₀ hD,mul_one]
      exact (hE 4 (by simp)).trans hDB
    have hm : MemLp (∑ e ∈ S, Y e) (4:ℕ) μ := memLp_finsetSum' _ fun e _ => hbd (hYm e) (hYb e) _
    rw [h₂]
    refine (lpNorm_sub_le hm (by norm_num)).trans ((add_le_add h₃ h₄).trans ?_)
    rw [← hc]
    nlinarith only [hc₁,hN]
  have hsq {f : Ω → ℝ} {b : ℝ} (hf : Measurable f) (hb : ∀ σ, |f σ| ≤ b) :
      Integrable (fun σ => f σ^2) μ := (hint hf hb hf hb).congr (.of_forall fun σ => (sq _).symm)
  have hU₂ : (∫ σ, U σ^2 ∂μ) ≤ 1+N := (second_fourth (π := μ) ⟨hU.measurable,hBU⟩).trans (by linarith only [hU₄])
  have hE₂ : (∫ σ, E σ^2 ∂μ) ≤ B^2 := by
    have h₁ := lpNorm_power hEm.aestronglyMeasurable (μ := μ) (k := 2) two_pos
    simp only [sq_abs] at h₁
    refine h₁.symm.trans_le (pow_le_pow_left₀ lpNorm_nonneg (hE 2 (by simp)) 2)
  let V := h.vector fun _ => U
  have hlU : Local 0 fun _ : Site → A => U := local_spins hU.measurable hBU
  have hlG : Local 0 fun _ : Site → A => G := local_spins hGm hGb
  have hlE : Local 0 fun _ : Site → A => E := local_spins hEm hBE
  have hvec {f : Ω → ℝ} (hf : Measurable f) (hl : Local 0 fun _ : Site → A => f) :
      ‖h.vector fun _ => f‖^2 ≤ ∫ σ, f σ^2 ∂μ := by
    have h₁ := (h.vector_moment hl two_pos).2
    have h₂ := moment_joint (ν := ν) P hf (fun x => |x|^2) (measurable_abs.pow_const 2)
    rw [h₂] at h₁
    simp only [sq_abs] at h₁
    refine le_trans (le_of_eq ?_) h₁
    rw [Lp.norm_def,← toReal_eLpNorm]
    rfl
  have hsum : ∑ e ∈ S, Layer.translate hh e V = h.vector (fun _ => G) + D⁻¹ • h.vector (fun _ => E) := by
    have h₁ (e : Site) : Layer.translate hh e V = h.vector fun _ => Y e := by
      rw [← h.vector_carry hν hh hlU e]
      refine congrArg h.vector (funext fun w => funext fun σ => ?_)
      change U (StatisticalMechanics.shift (Block.center 0 L e) σ) = _
      rw [center_node]
    have h₂ := h.vector_sum S (F := fun e (_ : Site → A) => Y e) fun e _ =>
      local_spins (A := A) (hYm e) (hYb e)
    simp only [h₁]
    rw [← h₂,← h.vector_mul hlE,← h.vector_add hlG (hlE.const_mul _)]
    exact congrArg h.vector (funext fun w => funext fun σ => he σ)
  have hleft : ∑ e ∈ S, (∫ σ, U σ * Y e σ ∂μ) = (∫ σ, U σ * G σ ∂μ) + D⁻¹*∫ σ, U σ * E σ ∂μ := by
    rw [← integral_finsetSum S fun e _ => hint hU.measurable hBU (hYm e) (hYb e),← integral_const_mul]
    refine Eq.trans (integral_congr_ae (.of_forall fun σ => ?_)) (integral_add (hint hU.measurable hBU hGm hGb)
      ((hint hU.measurable hBU hEm hBE).const_mul _))
    change ∑ e ∈ S, U σ * Y e σ = U σ * G σ + D⁻¹*(U σ * E σ)
    rw [← mul_sum,he]
    ring
  have hUE : |∫ σ, U σ * E σ ∂μ| ≤ (1+N)+B^2 := by
    refine abs_integral_le_integral_abs.trans ((integral_mono_of_nonneg (.of_forall fun σ => abs_nonneg _)
      ((hsq hU.measurable hBU).add (hsq hEm hBE)) (.of_forall fun σ => ?_)).trans
        ((integral_add (hsq hU.measurable hBU) (hsq hEm hBE)).trans_le (add_le_add hU₂ hE₂)))
    change |U σ * E σ| ≤ U σ^2 + E σ^2
    rw [abs_le]
    constructor <;> nlinarith only [sq_nonneg (U σ + E σ),sq_nonneg (U σ - E σ)]
  have hVE : |⟪V,h.vector fun _ => E⟫| ≤ (1+N)+B^2 := by
    refine (abs_real_inner_le_norm _ _).trans ?_
    have h₁ : ‖V‖^2 ≤ 1+N := (hvec hU.measurable hlU).trans hU₂
    have h₂ : ‖h.vector fun _ => E‖^2 ≤ B^2 := (hvec hEm hlE).trans hE₂
    have h₃ : ‖V‖*‖h.vector fun _ => E‖ ≤ ‖V‖^2 + ‖h.vector fun _ => E‖^2 := by
      nlinarith only [sq_nonneg (‖V‖ - ‖h.vector fun _ => E‖),sq_nonneg (‖V‖ + ‖h.vector fun _ => E‖)]
    linarith only [h₁,h₂,h₃]
  have hmain := hout (G := G) (n := R-6) (by omega)
    (one_le_pow₀ (by rw [← hc]; nlinarith only [hc₁,hN]) : (1:ℝ) ≤ (2*((2*R+1)^3*N))^4) ⟨hGm,hGb⟩
    (fun σ τ hx => by simp only [G]; exact congrArg (fun x => D⁻¹*(x - S.card*a)) (shell_away hR hx)) hG₄
  rw [sum_sub_distrib,← inner_sum]
  change |∑ e ∈ S, (∫ σ, U σ * Y e σ ∂μ) - ⟪V,∑ e ∈ S, Layer.translate hh e V⟫| ≤ _
  rw [hsum,hleft,inner_add_right,real_inner_smul_right]
  have k₁ : (∫ σ, U σ * G σ ∂μ) + D⁻¹*(∫ σ, U σ * E σ ∂μ) - (⟪V,h.vector fun _ => G⟫ + D⁻¹*⟪V,h.vector fun _ => E⟫) =
      ((∫ σ, U σ * G σ ∂μ) - ⟪V,h.vector fun _ => G⟫) + D⁻¹*((∫ σ, U σ * E σ ∂μ) - ⟪V,h.vector fun _ => E⟫) := by ring
  rw [k₁]
  refine (abs_add_le _ _).trans (add_le_add hmain ?_)
  rw [abs_mul,abs_of_pos (inv_pos.mpr hD),inv_mul_le_iff₀ hD]
  have k₂ := (abs_sub (∫ σ, U σ * E σ ∂μ) ⟪V,h.vector fun _ => E⟫).trans (add_le_add hUE hVE)
  refine k₂.trans (le_trans ?_ (hDη.trans_eq (mul_comm _ _)))
  nlinarith only [hN,hB,mul_nonneg (by linarith only [hN] : (0:ℝ) ≤ N) hB,sq_nonneg B,
    mul_nonneg (by linarith only [hN] : (0:ℝ) ≤ N) (sq_nonneg B)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Contact
end
