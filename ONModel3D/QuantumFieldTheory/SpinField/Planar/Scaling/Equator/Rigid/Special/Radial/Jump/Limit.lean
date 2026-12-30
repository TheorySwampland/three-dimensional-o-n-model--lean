module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Jump.Trace
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Jump.Fubini
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Linarith

/-! Averaging the normal jump over moving separated test words gives the time derivative of the central mark. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Jump

open Critical Filter MeasureTheory NonGaussian Set
open Critical.Rotation (Plane)
open NonGaussian.Harmonic.Spectrum (place place_time)
open Axis.Probe (Letter)
open Axis.Purity.Insert (Grid Column)
open Planar.Stress.WardFlux (entry)
open Planar.Stress.WardFlux.Single (Fields)
open Selection.Network.Eliminate.Origin.Cap
open QFTInfra.Foundation QFTInfra.CFT
open scoped Topology ContDiff

variable {n m : ℕ} {Q : FieldLaw 2} {L : Fin n → Letter}
    {d : Fin n → ℝ} {i : Fin n} {s q : ℝ} {y : Fin n → Plane}
    {G : ScalarStressKernel 2 (Fin 2)}

open Planar.Stress.WardFlux.Single (LocalLaw)

variable {Δ : ℝ} {a b : ℝ → Fin n → ℝ}

private theorem avoids (d : Fin n → ℝ) :
    ∀ᶠ s : ℝ in 𝓝[>] 0, ∀ j, d j ≠ -s ∧ d j ≠ s := by
  refine eventually_all.mpr fun j => ?_
  by_cases h : d j = 0
  · filter_upwards [self_mem_nhdsWithin] with s hs
    have hs' : 0 < s := hs
    exact ⟨by linarith,by linarith⟩
  have hi : Tendsto (fun s : ℝ => s) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_right nhdsWithin_le_nhds
  filter_upwards [hi.eventually_ne (Ne.symm h),hi.neg.eventually_ne (by rw [neg_zero]; exact Ne.symm h : -0 ≠ d j)]
    with s h₁ h₂ using ⟨h₂.symm,h₁.symm⟩

private theorem stationary (hw : LocalLaw G (normalizedKernel Q) Δ)
    (hg : Fields G) (hq : 0 < q) (hc : Covered L i q) (hd : Function.Injective d) (hi : d i = 0)
    (hy : y ∈ pack L) :
    Tendsto (fun s => reading G L q d (-s) y - reading G L q d s y) (𝓝[>] 0)
      (𝓝 (fderiv ℝ (normalizedKernel Q n (color L)) (stamp d y)
        (Pi.single i (QFTInfra.CFT.axis 0)))) := by
  let c (j : Fin n) : ℝ := if i = j then 1 else 0
  have he (j) : (stamp d y j 0 = 0 ∧
      plateAt q =ᶠ[𝓝 ⟨stamp d y j 1,stamp d y j 2⟩] fun _ => c j) ∨
      (stamp d y j 0 ≠ 0 ∧ c j = 0) := by
    rw [stamp_time,stamp_space]
    by_cases h : i = j
    · subst j
      exact .inl ⟨hi,by simpa only [c,ite_true] using hc _ (hy i (mem_univ i))⟩
    · exact .inr ⟨fun h' => h (hd (hi.trans h'.symm)),ite_eq_right h⟩
  have hl := Traction.plane_jump hw hg (color L) (stamp_injective hd y)
    (plateAt_smooth q) (plateAt_compact hq) he
  simp only [c,ite_mul,one_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,ite_true] at hl
  refine hl.congr' ?_
  filter_upwards [avoids d] with s hs
  unfold reading
  rw [← integral_sub (reading_integrable hg L hd (fun j => (hs j).1) hq y)
    (reading_integrable hg L hd (fun j => (hs j).2) hq y)]
  simp only [mul_sub]
  rfl

theorem averaged (hw : LocalLaw G (normalizedKernel Q) Δ) (hg : Fields G)
    (hq : 0 < q) (hc : Covered L i q) (ha : Path d i (-1) a) (hb : Path d i 1 b) :
    Tendsto (fun s => ∫ y, weight Q L y * (reading G L q (a s) (-s) y -
      reading G L q (b s) s y)) (𝓝[>] 0) (𝓝 (slope Q L d i)) := by
  obtain ⟨A,hA,ha',h₁⟩ := ha.traces (.inr rfl) hg hq hc
  obtain ⟨B,hB,hb',h₂⟩ := hb.traces (.inl rfl) hg hq hc
  simp only [neg_one_mul] at ha' h₁
  simp only [one_mul] at hb' h₂
  have hi := (weight_continuous Q L).integrable_of_hasCompactSupport
    (μ := volume) (weight_compact Q L)
  refine tendsto_integral_filter_of_dominated_convergence
    (fun y => |weight Q L y| * (A+B)) ?_ ?_ (hi.abs.mul_const _) ?_
  · filter_upwards [self_mem_nhdsWithin] with s hs
    have hs' : 0 < s := hs
    have hna := ha.away s hs'
    have hnb := hb.away s hs'
    rw [neg_one_mul] at hna
    rw [one_mul] at hnb
    simp only [mul_sub]
    exact ((weighted_integrable hg Q L hq (ha.injective _ hs'.le) hna).sub
      (weighted_integrable hg Q L hq (hb.injective _ hs'.le) hnb)).aestronglyMeasurable
  · filter_upwards [ha',hb'] with s h₁ h₂
    refine .of_forall fun y => ?_
    by_cases h : weight Q L y = 0
    · simp only [h,zero_mul,norm_zero,abs_zero,le_refl]
    rw [Real.norm_eq_abs,abs_mul]
    exact mul_le_mul_of_nonneg_left ((abs_sub _ _).trans
      (add_le_add (h₁ y (mem_pack h)) (h₂ y (mem_pack h)))) (abs_nonneg _)
  · refine .of_forall fun y => ?_
    by_cases h : weight Q L y = 0
    · simp only [h,zero_mul,tendsto_const_nhds]
    obtain ⟨x,hx,hx'⟩ := h₁ y (mem_pack h)
    obtain ⟨z,hz,hz'⟩ := h₂ y (mem_pack h)
    have he := tendsto_nhds_unique (hx'.sub hz')
      (stationary hw hg hq hc ha.fixed.1 ha.fixed.2 (mem_pack h))
    exact he ▸ (hx.sub hz).const_mul (weight Q L y)

theorem sheet_jump (hw : LocalLaw G (normalizedKernel Q) Δ) (hg : Fields G)
    (hq : 0 < q) (hc : Covered L i q) (ha : Path d i (-1) a) (hb : Path d i 1 b) :
    Tendsto (fun s => ∫ z, plateAt q z * (sheet G Q L (a s) (-s) z - sheet G Q L (b s) s z))
      (𝓝[>] 0) (𝓝 (slope Q L d i)) := by
  refine (averaged hw hg hq hc ha hb).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hs' : 0 < s := hs
  have hna := ha.away s hs'
  have hnb := hb.away s hs'
  rw [neg_one_mul] at hna
  rw [one_mul] at hnb
  exact plate_swap_sub hg Q L hq (ha.injective _ hs'.le) hna (hb.injective _ hs'.le) hnb

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Jump
