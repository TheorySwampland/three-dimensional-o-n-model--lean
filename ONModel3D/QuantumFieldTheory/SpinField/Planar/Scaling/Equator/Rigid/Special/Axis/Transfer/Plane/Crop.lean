module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Transfer.Plane.Local
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Embedding.Local.Bound
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Charge.Truncation
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Linarith

/-! Square-integrable local approximations yield bounded digit readings after clipping. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Transfer

open Critical Scaling Filter MeasureTheory StatisticalMechanics
open Scaling.Equator.Loop.Time
open Scaling.Equator.Plane (place block mem_block)
open Scaling.Equator.Contact.Outer.Entry (seen_eq_information)
open Scaling.Equator.Contact.Outer.Entry.Reveal (seen seen_le)
open Recovery.Plane
open NonGaussian (betaChi)
open NonGaussian.Charge.Truncation (clip clip_eq continuous_clip abs_clip abs_clip_le abs_sub_clip_le)
open UniqueCFT.Entropy
open scoped Topology

private theorem clip_square_error {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} {X : Ξ → ℝ}
    (hX : MemLp X 2 ρ) {ε : ℝ} (hε : 0 < ε) :
    ∃ c > (0:ℝ), (∫ ξ, (clip c (X ξ) - X ξ)^2 ∂ρ) < ε := by
  have ht : Tendsto (fun c : ℝ => ∫ ξ, (clip c (X ξ) - X ξ)^2 ∂ρ) atTop
      (𝓝 (∫ _ : Ξ, (0:ℝ) ∂ρ)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun ξ => 4 * X ξ ^ 2)
      (.of_forall fun c => ((continuous_id.pow 2).comp_aestronglyMeasurable
        (((continuous_clip c).comp_aestronglyMeasurable hX.aestronglyMeasurable).sub
          hX.aestronglyMeasurable))) ?_ (hX.integrable_sq.const_mul 4) ?_
    · filter_upwards [eventually_ge_atTop (0:ℝ)] with c hc
      refine .of_forall fun ξ => ?_
      rw [Real.norm_of_nonneg (sq_nonneg _),← sq_abs (clip c (X ξ) - X ξ),← sq_abs (X ξ)]
      have hb : |clip c (X ξ) - X ξ| ≤ 2 * |X ξ| :=
        (abs_sub _ _).trans (by linarith only [abs_clip_le hc (X ξ)])
      exact (pow_le_pow_left₀ (abs_nonneg _) hb 2).trans_eq (by rw [mul_pow]; norm_num)
    · refine .of_forall fun ξ => tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop |X ξ|] with c hc
      rw [clip_eq hc,sub_self,zero_pow (by decide : 2 ≠ 0)]
  rw [integral_zero] at ht
  exact ((eventually_gt_atTop (0:ℝ)).and (ht.eventually_lt_const hε)).exists

variable {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {μ : FieldLaw 2}
    {π : ℕ → Ξ → SpinConfiguration 2} {G : Ξ → Field 2}
    {S : LatticeFamily} {z : Spacing → Spacing} {a : ℕ → Spacing}
    (r : Realization ρ ν.toMeasure μ π G (fun n => Recovery.Strong.Mesh.field S z (a n)))
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (ha : Vanishing a) (hl : Tendsto (fun n => law ν S z (a n)) atTop (𝓝 μ))
    (hn : μ.toMeasure ≠ Measure.dirac (0 : Field 2))
    {U : Ultrafilter ℕ} (hu : (U : Filter ℕ) ≤ atTop)
    {V : Ultrafilter Light.Index} (hv : (V : Filter Light.Index) ≤ Light.mesh U)
    {t : ℕ → ℝ} (ht : Tendsto t atTop atTop) (he : ∀ n, (a n).val = (Real.exp (t n))⁻¹)
    {D : Set ℂ}

theorem plane_local_of_approximants (x : space μ) {X : Field 2 → ℝ}
    (hx : ⇑x.val =ᵐ[μ.toMeasure] fun ω => (X ω : ℂ))
    (h : ∀ ε > (0:ℝ), ∃ (A : ℕ → Finset Sweep.Site) (Y : ℕ → SpinConfiguration 2 → ℝ),
      (∀ n, Measurable (Y n) ∧ DependsOn (Y n) (place '' (A n : Set Sweep.Site))) ∧
      Light.Plane.InRect V t D (fun i _ => A i) ∧
      ∀ᶠ n in atTop, Integrable (fun ξ => (Y n (π n ξ) - X (G ξ))^2) ρ ∧
        (∫ ξ, (Y n (π n ξ) - X (G ξ))^2 ∂ρ) ≤ ε) :
    Embedding.j r hν hS ha hl hn hu hv ht he x ∈ UniqueCFT.Modular.localSpace
      (Light.Plane.localNet hν hv (ht.mono_left hu) D) (Light.Plane.origin hν hv (ht.mono_left hu)) := by
  refine plane_local_of_scaled_readings r hν hS ha hl hn hu hv ht he x hx fun ε hε => ?_
  have hsmall : 0 < ε/9 := by positivity
  have hX : MemLp X 2 μ.toMeasure := (Lp.memLp x.val).re.ae_eq
    (hx.mono fun _ hω => by simp only [RCLike.re_eq_complex_re,hω,Complex.ofReal_re])
  have hG : MemLp (X ∘ G) 2 ρ := hX.comp_measurePreserving r.field
  obtain ⟨c,hc,hTail⟩ := clip_square_error hG hsmall
  obtain ⟨A,Y,hY,hA,hfit⟩ := h _ hsmall
  let Z (n : ℕ) (σ : SpinConfiguration 2) := clip c (Y n σ) / c
  have hm (n : ℕ) : Measurable (Z n) := ((continuous_clip c).measurable.comp (hY n).1).div_const c
  have hbnd (n : ℕ) (σ : SpinConfiguration 2) : |Z n σ| ≤ 1 := by
    change |clip c (Y n σ) / c| ≤ 1
    rw [abs_div,abs_of_pos hc,div_le_iff₀ hc,one_mul]
    exact abs_clip hc.le _
  have hZ (n : ℕ) : MemLp (Z n) 2 ν.toMeasure := MemLp.of_bound (hm n).aestronglyMeasurable 1
    (.of_forall fun σ => (Real.norm_eq_abs _).trans_le (hbnd n σ))
  have hs (n : ℕ) : Measurable[seen (A n)] (Z n) := by
    rw [seen_eq_information]
    apply Recovery.Cell.measurable_local (hm n)
    intro σ τ hστ
    exact congrArg (fun y => clip c y / c) ((hY n).2 hστ)
  have hbudget : 0 < (ε/9) / c^2 := div_pos hsmall (sq_pos_of_pos hc)
  choose b k hk hread using fun n => Embedding.Local.approximate ν (hm n) (hbnd n) (A n) hbudget
  have hcond (n : ℕ) : ν.toMeasure[Z n | seen (A n)] = Z n :=
    condExp_of_stronglyMeasurable (seen_le (A n)) (hs n).stronglyMeasurable
      ((hZ n).integrable (by norm_num))
  have hscale (n : ℕ) (σ : SpinConfiguration 2) : c * Z n σ = clip c (Y n σ) := by
    change c * (clip c (Y n σ) / c) = _
    rw [mul_comm,div_mul_cancel₀ _ hc.ne']
  let B (n : ℕ) (ξ : Ξ) := c * (b n).value (π n ξ)
  let P (n : ℕ) (ξ : Ξ) := clip c (Y n (π n ξ))
  let W (ξ : Ξ) := clip c (X (G ξ))
  have hP (n : ℕ) : MemLp (P n) 2 ρ := MemLp.of_bound
    (((continuous_clip c).measurable.comp ((hY n).1.comp (r.mesh n).measurable)).aestronglyMeasurable) c
    (.of_forall fun ξ => (Real.norm_eq_abs _).trans_le (abs_clip hc.le _))
  have hW : MemLp W 2 ρ := MemLp.of_bound
    ((continuous_clip c).comp_aestronglyMeasurable hG.aestronglyMeasurable) c
    (.of_forall fun ξ => (Real.norm_eq_abs _).trans_le (abs_clip hc.le _))
  have hB (n : ℕ) : MemLp (B n) 2 ρ := by
    have hmB : Measurable (B n) := measurable_const.mul
      ((Embedding.Local.measurable_value (b n)).comp (r.mesh n).measurable)
    exact MemLp.of_bound hmB.aestronglyMeasurable c (.of_forall fun ξ => by
        change ‖c * (b n).value (π n ξ)‖ ≤ c
        rw [Real.norm_eq_abs,abs_mul,abs_of_pos hc]
        exact mul_le_of_le_one_right hc.le ((b n).le_one _))
  have h₁ (n : ℕ) : (∫ ξ, (B n ξ - P n ξ)^2 ∂ρ) < ε/9 := by
    have hr := hread n
    rw [hcond] at hr
    calc
      _ = c^2 * (∫ ξ, ((b n).value (π n ξ) - Z n (π n ξ))^2 ∂ρ) := by
        rw [← integral_const_mul]
        refine integral_congr_ae (.of_forall fun ξ => ?_)
        change (c * (b n).value (π n ξ) - clip c (Y n (π n ξ)))^2 =
          c^2 * ((b n).value (π n ξ) - Z n (π n ξ))^2
        rw [← mul_pow,mul_sub,hscale]
      _ = c^2 * (∫ σ, ((b n).value σ - Z n σ)^2 ∂ν.toMeasure) := by
        rw [Embedding.Local.sample_gap (r.mesh n) (Embedding.Local.measurable_value (b n)) (hm n)]
      _ < c^2 * ((ε/9)/c^2) := mul_lt_mul_of_pos_left hr (sq_pos_of_pos hc)
      _ = ε/9 := by rw [mul_comm,div_mul_cancel₀ _ (sq_pos_of_pos hc).ne']
  refine ⟨c,hc,A,b,fun n i hi => (mem_block.mp (hk n ▸ hi)).1,hA,?_⟩
  filter_upwards [hfit] with n hₙ
  have h₂ : (∫ ξ, (P n ξ - W ξ)^2 ∂ρ) ≤ ε/9 :=
    (integral_mono ((hP n).sub hW).integrable_sq hₙ.1
      (fun ξ => sq_le_sq.mpr (abs_sub_clip_le c (Y n (π n ξ)) (X (G ξ))))).trans hₙ.2
  refine (Recovery.Strong.Coupling.chain (hB n) (hP n) hW hG).trans ?_
  exact (mul_le_mul_of_nonneg_left (add_le_add (add_le_add (h₁ n).le h₂) hTail.le)
    (by norm_num : (0:ℝ) ≤ 3)).trans_eq (by ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Transfer
end
