module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Contact.Operator
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Local.Recenter

/-! A single Taylor bound holds throughout the smaller real arc and over all chain lengths, colors, and velocity components. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start

open Network Network.Flow
open scoped Classical

variable {V G H : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup H] [NormedSpace ℝ H]
    {k l m n : ℕ}

namespace Contact

open QFTInfra.Foundation (Point radius)
open Network.Flow.Room
open Network.Volume (unitVolume unitVolume_pos)
open Support (Carrier Fiber)
open Letter.Period.Magnetic (N)
open Stress.Fixed.Construction.Mesh.Root (embed)

variable {κ : Type} {F : Frame κ} {T : Tuning κ} {w v : Flow.Family} {q : Flow.Sphere}
    {r u K ε : ℝ} {X Y : Finset Site} {a : Fin w.1} {η : Wide}

open Filter
open scoped Topology NNReal ENNReal

variable {d : ℕ}

structure Series (f : ℝ → Table.Map (Index d)) (K : ℝ) (s : ℝ≥0) (t : ℝ) where
  z : ℕ → Table.Map (Index d)
  bound : ∀ k, ‖z k‖ ≤ K^(k+1)
  sum : ∀ x : ℝ, ‖x‖ < (s:ℝ) → HasSum (fun k => x^k • z k) (f (t+x))

theorem center (f : ℝ → Table.Map (Index d)) (ha : AnalyticAt ℝ f 0) :
    ∃ K ≥ (1:ℝ), ∃ s > (0:ℝ≥0), ∀ᶠ t in 𝓝 (0:ℝ),
      ‖t‖ < (s : ℝ) ∧ Nonempty (Series f K s t) := by
  obtain ⟨p,R,h⟩ := ha
  obtain ⟨r,hr,hr'⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp h.r_pos
  obtain ⟨s,hs,hs'⟩ := ENNReal.lt_iff_exists_add_pos_lt.mp hr'
  have hr₀ : 0 < (r : ℝ) := ENNReal.coe_pos.mp hr
  have hs₀ : 0 < (s : ℝ) := hs
  obtain ⟨C,hC,hb⟩ := Path.shifted_bound (hs'.trans_le h.r_le)
  let M := max 1 (max C (s : ℝ)⁻¹)
  have hM : 1 ≤ M := le_max_left _ _
  have ht : Tendsto (fun t : ℝ => ‖t‖) (𝓝 0) (𝓝 0) := by
    simpa only [norm_zero] using continuous_norm.tendsto (0:ℝ)
  refine ⟨M,hM,s,hs,?_⟩
  filter_upwards [ht.eventually_le_const hr₀,ht.eventually (gt_mem_nhds hs₀)] with t h₁ h₂
  have h₃ : (‖t‖₊ : ℝ≥0∞) ≤ r := ENNReal.coe_le_coe.mpr h₁
  have h₄ : (s : ℝ≥0∞) < R - ‖t‖₊ := by
    rw [lt_tsub_iff_right,add_comm]
    exact (add_le_add_left h₃ _).trans_lt hs'
  have he := (h.changeOrigin (h₃.trans_lt hr')).mono (ENNReal.coe_pos.mpr hs) h₄.le
  rw [zero_add] at he
  refine ⟨h₂,⟨⟨(p.changeOrigin t).coeff,fun j => ?_,fun x hx => ?_⟩⟩⟩
  · have hd : ‖(p.changeOrigin t).coeff j‖ ≤ ‖p.changeOrigin t j‖ := by
      simpa only [FormalMultilinearSeries.coeff,Pi.one_apply,norm_one,Finset.prod_const_one,mul_one]
        using (p.changeOrigin t j).le_opNorm 1
    refine hd.trans (((le_div_iff₀ (pow_pos hs₀ j)).mpr (hb t h₁ j)).trans ?_)
    rw [div_eq_mul_inv,← inv_pow,pow_succ']
    exact mul_le_mul ((le_max_left _ _).trans (le_max_right _ _))
      (pow_le_pow_left₀ (inv_pos.mpr hs₀).le
        ((le_max_right _ _).trans (le_max_right _ _)) _) (by positivity) (zero_le_one.trans hM)
  have hx' : x ∈ Metric.eball 0 (s : ℝ≥0∞) :=
    mem_eball_zero_iff.mpr (ENNReal.coe_lt_coe.mpr (show ‖x‖₊ < s from hx))
  exact (he.hasSum hx').congr_fun fun j => by
    rw [FormalMultilinearSeries.apply_eq_pow_smul_coeff]

end Contact

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start
end
