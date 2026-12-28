module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Reconstruction.Spectral.Integral
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Reconstruction.Spectral.Tail

/-! The compactly supported readings of a positive extension determine
the entire sampled transform. The proof first bounds the two radial
integrals and then applies the two-sided geometric estimate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Reconstruction.Spectral

open Filter MeasureTheory
open Finsupp (linearCombination single)
open Crossing (Sector)
open scoped Topology CompactlySupported

variable {g : Sector} {e : ℝ} {p : Node → ℝ}
  {Λ : C_c(region g e, ℝ) →ₚ[ℝ] ℝ}

theorem Compatible.mode_integrable (h : Compatible mode p Λ) (i : Node) :
    Integrable (mode i) (RealRMK.rieszMeasure Λ) := by
  obtain ⟨a,b,ha,hb⟩ := surrounding i
  have hx := h.integrable _ (mode_continuous _) (fun x => (positive_small a x).le)
  have hy := h.integrable _ (mode_continuous _) (fun x => (positive_large b x).le)
  exact (hx.add hy).mono' (mode_continuous i).aestronglyMeasurable
    (Eventually.of_forall (mode_majorant ha hb))

theorem Compatible.integral (h : Compatible mode p Λ) (i : Node) :
    (∫ x, mode i x ∂RealRMK.rieszMeasure Λ) = p i := by
  obtain ⟨a,b,ha,hb⟩ := surrounding i
  let r := small a / ‖pointAt i‖
  let t := ‖pointAt i‖ / large b
  have hp := norm_pos_iff.mpr (node_interior i).1
  have hr : Tendsto (fun n : ℕ => r^n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg (small_pos a).le hp.le)
      ((div_lt_one hp).mpr ha)
  have ht : Tendsto (fun n : ℕ => t^n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg hp.le (large_pos b).le)
      ((div_lt_one (large_pos b)).mpr hb)
  let j : Node := .inr (false,a)
  let k : Node := .inr (true,b)
  have hv := (hr.mul_const (p j)).add (ht.mul_const (p k))
  rw [zero_mul,zero_mul,add_zero] at hv
  have hl := ((trim_tendsto (mode_continuous i) (h.mode_integrable i)).const_sub (p i)).abs
  have h₀ : |p i - ∫ x, mode i x ∂RealRMK.rieszMeasure Λ| ≤ 0 := by
    refine le_of_tendsto_of_tendsto' hl hv fun n => ?_
    let c := single j (r^n) + single k (t^n)
    have hc : ∀ x : region g e, |mode i x - trim n (mode_continuous i) x| ≤ linearCombination ℝ mode c x := by
      intro x
      simp only [trim_apply,c,map_add,Finsupp.linearCombination_single]
      exact tail_bound ha hb n x
    have hb' := h.control i _ c hc
    simp only [c,map_add,Finsupp.linearCombination_single] at hb'
    exact hb'
  exact (sub_eq_zero.mp (abs_nonpos_iff.mp h₀)).symm

def Positive (g : Sector) (e : ℝ) (p : Node → ℝ) : Prop :=
  ∀ c, 0 ≤ linearCombination ℝ (mode (g := g) (e := e)) c → 0 ≤ linearCombination ℝ p c

theorem Positive.represent (h : Positive g e p) :
    ∃ μ : Measure (region g e), ∀ i : Node,
      Integrable (mode i) μ ∧ (∫ x, mode i x ∂μ) = p i := by
  obtain ⟨A,hA⟩ := positive_extension _ _ _ (mode_continuous _) (positive_small 0) h
  have h' : Compatible mode p A := hA
  exact ⟨RealRMK.rieszMeasure A,fun i => ⟨h'.mode_integrable i,h'.integral i⟩⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Reconstruction.Spectral
end
