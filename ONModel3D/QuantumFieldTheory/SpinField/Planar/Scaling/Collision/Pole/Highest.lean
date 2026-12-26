module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Pole.Far
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Pole.Highest.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Pole.Highest.Cap
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Pole.Highest.Identity

/-! At the highest surviving charge the same normalized reading can
be evaluated in two ways. The remote limit is taken first. Only the
half-space pointing into the slab is needed for the near limit. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Pole

open Filter QFTInfra.Foundation
open List (replicate)
open scoped Topology

variable {ν : State} {S : LatticeFamily} {z : UnitFn} {μ : FieldLaw 2} {Δ : ℝ}
  {b : ℕ → ℝ} {k d : ℕ}

theorem far_highest (h : Input ν S z μ Δ) (hg : GridLimit ν z (powerKernel Δ))
    (hu : UnitCovariance μ Δ) (hc : CollisionLaw μ Δ b)
    (hd : Terminal.Degree b (k+1)) (hk : 2 ≤ k+1) :
    Tendsto (fun a : Point 2 × ℝ => far ν z Δ k a.1 a.2)
      cone (𝓝 (2 * (1 - ((k+1:ℕ) : ℝ)⁻¹) * b (k+1))) := by
  rw [tendsto_iff_ultrafilter]
  intro U hU
  obtain ⟨F,hF,ht⟩ := Stable.cluster U ((high_result h.toRegular hg).filter_mono hU)
    (fun i j => by
      obtain ⟨C,hC⟩ := high_pair h hg hu hc i j
      exact ⟨C,hC.filter_mono hU⟩)
  have hconst (p : List Bool) (he : p.length = k+1) :
      F p (replicate (k+1) true) = (b (k+1) : ℂ) :=
    tendsto_nhds_unique (ht _ _) ((high_far h hg hc p he).mono_left hU)
  have hz (i) : F (replicate (k+1+1) i) (false::replicate (k+1) true) = 0 :=
    tendsto_nhds_unique_of_eventuallyEq (ht _ _) tendsto_const_nhds
      ((high_zero h hg hc hd i).filter_mono hU)
  have hx := tendsto_nhds_unique (ht [true] [false]) ((high_near h hg hu).mono_left hU)
  have hy := tendsto_nhds_unique (ht [false] [false]) ((high_other h hg hu).mono_left hU)
  rw [← highest_identity hF hk (hd.positive _ le_rfl) hconst hz hx hy]
  have hr : Tendsto
      (fun a => Top.D (high ν z Δ a) (false :: replicate (k+1) true) true false (k+1) 2)
      (U : Filter _) (𝓝 (Top.D F (false :: replicate (k+1) true) true false (k+1) 2)) :=
    (Complex.continuous_re.tendsto _).comp (ht _ _)
  exact hr.congr fun a => high_two ν z Δ k a

theorem highest (h : Input ν S z μ Δ) (hg : GridLimit ν z (powerKernel Δ))
    (hu : UnitCovariance μ Δ) (hc : CollisionLaw μ Δ b)
    (hd : Terminal.Degree b d) (hk : 2 ≤ d) :
    Tendsto (leg ν z Δ tip) inward (𝓝 (2 * (1 - (d:ℝ)⁻¹))) := by
  cases d with
  | zero => omega
  | succ k =>
    apply tendsto_of_cone
    have hb := (hd.positive _ le_rfl).ne'
    have h₁ := far_highest h hg hu hc hd hk
    have h₂ := (far_compare h hg hu hc k).mono_left cone_le
    have hr := (h₁.sub h₂).div_const (b (k+1))
    rw [sub_zero,mul_div_cancel_right₀ _ hb] at hr
    refine hr.congr fun a => ?_
    rw [sub_sub_cancel,mul_div_cancel_left₀ _ hb]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Pole
