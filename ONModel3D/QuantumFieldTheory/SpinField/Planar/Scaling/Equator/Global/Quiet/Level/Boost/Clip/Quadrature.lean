module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Boost.Clip.Node
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Prepare.Stack.Grid
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Prepare.Tilt.Real
import Mathlib.Tactic.Positivity

/-! The angular Riemann sum, its common scale, and its strong limit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Boost.Clip

open Critical Filter MeasureTheory Real Set
open Recovery.Plane (space)
open scoped Topology

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Q : FieldLaw 2} {M : VonNeumannAlgebra H} {j : space Q →ₗᵢ[ℂ] H}
    {σ L : ℝ} {n : ℕ} {Y : ℝ → Lp ℝ 2 Q.toMeasure}

variable (ht : ∀ θ, MeasurePreserving (tiltField θ) Q.toMeasure Q.toMeasure)
    {x : Lp ℝ 2 Q.toMeasure}

variable (f : ℝ → ℝ)

def rolled (n : ℕ) (Z : ℕ → Lp ℝ 2 Q.toMeasure) (i : ℕ) :=
  Lp.compMeasurePreserving _ (ht (f ((i:ℝ)*(π/n)))) (Z i)

def total (n : ℕ) (Z : ℕ → Lp ℝ 2 Q.toMeasure) : Lp ℝ 2 Q.toMeasure :=
  (π/n) • ∑ i ∈ Finset.range n, rolled ht f n Z i

theorem total_tame (hn : 0 < n) {Z : ℕ → Lp ℝ 2 Q.toMeasure}
    (hZ : ∀ i < n, Tame Q.toMeasure rate σ (Z i)) :
    Tame Q.toMeasure rate (π*σ) (total ht f n Z) := by
  have hh := Fan.total_tame (U := fun i : Fin n => rolled ht f n Z i) (σ := σ) hn fun i =>
    ((hZ i i.isLt).comp (ht _)).congr (Lp.coeFn_compMeasurePreserving _ (ht _)).symm
  rw [total,← Fin.sum_univ_eq_sum_range]
  exact hh

theorem total_ae {Z : ℕ → Lp ℝ 2 Q.toMeasure} {V : ℕ → Field 2 → ℝ}
    (hZ : ∀ i < n, ⇑(Z i) =ᵐ[Q.toMeasure] V i) :
    ⇑(total ht f n Z) =ᵐ[Q.toMeasure]
      fun w => (π/n) * ∑ i ∈ Finset.range n, V i (tiltField (f ((i:ℝ)*(π/n))) w) := by
  have hh (i : ℕ) (hi : i ∈ Finset.range n) : ⇑(rolled ht f n Z i) =ᵐ[Q.toMeasure]
      V i ∘ tiltField (f ((i:ℝ)*(π/n))) :=
    (Lp.coeFn_compMeasurePreserving (Z i) (ht _)).trans
      ((ht _).quasiMeasurePreserving.ae_eq_comp (hZ i (Finset.mem_range.mp hi)))
  filter_upwards [Lp.coeFn_smul (π/n) (∑ i ∈ Finset.range n, rolled ht f n Z i),
    Lp.coeFn_fun_finsetSum (Finset.range n) (rolled ht f n Z),ae_all_iff.mpr
      (fun i => ae_all_iff.mpr (hh i))] with w h₁ h₂ h₃
  rw [total,h₁,Pi.smul_apply,h₂,smul_eq_mul]
  exact congrArg ((π/n) * ·) (Finset.sum_congr rfl h₃)

theorem total_error (hn : 0 < n) {Z U : ℕ → Lp ℝ 2 Q.toMeasure} {r : ℝ}
    (hZ : ∀ i < n, ‖Z i - U i‖ ≤ r) : ‖total ht f n Z - total ht f n U‖ ≤ π*r := by
  rw [total,total,← smul_sub,← Finset.sum_sub_distrib,norm_smul,
    Real.norm_of_nonneg (by positivity)]
  have hh (i : ℕ) (hi : i ∈ Finset.range n) : ‖rolled ht f n Z i - rolled ht f n U i‖ ≤ r := by
    rw [← dist_eq_norm,rolled,rolled,(Lp.isometry_compMeasurePreserving (ht _)).dist_eq,
      dist_eq_norm]
    exact hZ i (Finset.mem_range.mp hi)
  refine (mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum hh))
    (by positivity)).trans_eq ?_
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,← mul_assoc,
    div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hn.ne')]

set_option maxHeartbeats 1000000 in
theorem quadrature (hf : Continuous f) (hfI : MapsTo f (Icc 0 π) (Icc 0 π))
    (hY : ∀ θ ∈ Icc 0 π, Tame Q.toMeasure rate σ (Y θ))
    (hcont : Continuous Y)
    (hx : x = ∫ θ in 0..π, Lp.compMeasurePreserving _ (ht (f θ)) (Y (f θ))) :
    Tame Q.toMeasure rate (π*σ) x ∧
    Tendsto (fun n => total ht f n (fun i => Y (f ((i:ℝ)*(π/n))))) atTop (𝓝 x) := by
  let F := fun θ => Lp.compMeasurePreserving _ (ht (f θ)) (Y (f θ))
  have hc := (tilt_real_joint ht).comp ((hcont.comp hf).prodMk hf)
  change Continuous F at hc
  have h := Stack.quad_tendsto hc
  have he : (∫ θ in 0..π, F θ) = x := hx.symm
  rw [he] at h
  have hq : Tendsto (fun n => total ht f n (fun i => Y (f ((i:ℝ)*(π/n))))) atTop (𝓝 x) := by
    refine h.congr' (.of_forall fun n => ?_)
    unfold Stack.quad total
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Stack.node,mul_comm (π/n)]
    rfl
  refine ⟨(Polar.tame_closed Q (π*σ)).mem_of_tendsto hq ?_,hq⟩
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  exact total_tame ht f hn fun i hi => hY _ (hfI (show (i:ℝ)*(π/n) ∈ Icc 0 π from ⟨by positivity,normal hn hi.le⟩))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Boost.Clip
end
