module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Flat.Point
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Flat.Boundary
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Tensor.Definition
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Growth.Basic

/-! Along radii with vanishing one-step loss the ordinary two-point function
converges to the Newton kernel uniformly in every annulus,
large-charge/exponent.md. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Flat

open Filter MeasureTheory QFTInfra.Foundation
open QuantumFieldTheory.SpinField QuantumFieldTheory.SpinField.Critical
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticePoint)
open Tensor (point IsNewtonian)
open scoped Topology

variable {N : ℕ+} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)} {i j : Fin N}

theorem norm_point (n : ℕ) (x : Site) :
    ‖point (2^n) x‖ = Real.sqrt (∑ k, latticePoint (mesh n).val x k ^ 2) := by
  rw [EuclideanSpace.norm_eq]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Real.norm_eq_abs, sq_abs, latticePoint, mesh_val, point]
  simp only [Nat.cast_pow, Nat.cast_ofNat, div_eq_inv_mul]

theorem latticePoint_axis (n : ℕ) :
    latticePoint (mesh n).val (axis (2^n)) = Pi.single 0 1 := by
  funext k
  rw [latticePoint, mesh_val, axis]
  by_cases hk : k = 0
  · subst hk
    simp
  · simp [hk]

theorem newtonian_of_flat (hN : 2 ≤ N.val) (h : Threshold.BoundaryState β ν)
    {m : ℕ → ℕ} (hm : StrictMono m)
    (hf : Tendsto (fun n => loss (fun x => (h.point x).1) (m n + 1) -
      loss (fun x => (h.point x).1) (m n)) atTop (𝓝 0)) :
    IsNewtonian i j ν (fun n => 2^(m n)) := by
  obtain ⟨hi,h₀,hX⟩ := boundary_input hN h
  have hNp : (0:ℝ) < N := by exact_mod_cast N.pos
  intro a b ε ha hε
  by_contra hne
  obtain ⟨φ,hφ,hbad⟩ := extraction_of_frequently_atTop (not_eventually.mp hne)
  push Not at hbad
  choose x hxa hxb hxε using hbad
  have hbound (n : ℕ) : latticePoint (mesh (m (φ n))).val (x n) ∈
      Metric.closedBall (0 : Point 2) b := by
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg ((norm_nonneg _).trans (hxb n))]
    intro k
    refine le_trans ?_ (hxb n)
    rw [norm_point, Real.norm_eq_abs]
    exact Real.abs_le_sqrt (Finset.single_le_sum
      (f := fun k => latticePoint (mesh (m (φ n))).val (x n) k ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ k))
  obtain ⟨ξ,-,ψ,hψ,hξ⟩ := tendsto_subseq_of_bounded Metric.isBounded_closedBall hbound
  obtain ⟨k,μ,S,hk,hl,hs,ho,hd⟩ := exists_limit hi (hm.comp (hφ.comp hψ))
  let l (n : ℕ) : ℕ := φ (ψ (k n))
  have hmono : StrictMono fun n => m (l n) := hm.comp (hφ.comp (hψ.comp hk))
  obtain ⟨-,c,hc,hn⟩ := flat_limit hi h₀ hX hmono
    (hf.comp (hφ.comp (hψ.comp hk)).tendsto_atTop) hl hs ho hd
  have hx : Tendsto (fun n => latticePoint (mesh (m (l n))).val (x (ψ (k n)))) atTop (𝓝 ξ) :=
    hξ.comp hk.tendsto_atTop
  have hnorm : Tendsto (fun n => ‖point (2^(m (l n))) (x (ψ (k n)))‖) atTop
      (𝓝 (Real.sqrt (∑ k, ξ k ^ 2))) := by
    simp only [norm_point]
    exact (Real.continuous_sqrt.comp (continuous_finsetSum _ fun k _ =>
      (continuous_apply k).pow 2)).continuousAt.tendsto.comp hx
  have hpos : 0 < Real.sqrt (∑ k, ξ k ^ 2) :=
    ha.trans_le (ge_of_tendsto' hnorm fun n => hxa _)
  have hξ0 : ξ ≠ 0 := by
    rintro rfl
    simp at hpos
  have he0 : (Pi.single 0 1 : Point 2) ≠ 0 := by simp
  have h1 := point_limit hi hmono.tendsto_atTop hl hn hξ0 hx
  have h2 := point_limit hi hmono.tendsto_atTop hl hn he0 (x := fun n => axis (2^(m (l n))))
    (by simp only [latticePoint_axis]; exact tendsto_const_nhds)
  have hv : newtonValue (Pi.single 0 1) = (4 * Real.pi)⁻¹ := by
    simp [newtonValue, Pi.single_apply]
  have hπ := Real.pi_pos
  have h3 := h1.div h2 (by rw [hv]; positivity)
  have h4 := (h3.sub (hnorm.inv₀ hpos.ne')).abs
  have h5 : N * (c * newtonValue ξ) / (N * (c * newtonValue (Pi.single 0 1))) -
      (Real.sqrt (∑ k, ξ k ^ 2))⁻¹ = 0 := by
    rw [hv, newtonValue]
    field_simp
    ring
  rw [h5, abs_zero] at h4
  have h6 := ge_of_tendsto' h4 (b := ε) fun n => by
    refine (hxε (ψ (k n))).le.trans_eq ?_
    simp only [Pi.div_apply, axial, Growth.charge_one h.stationary h.isotropic]
    have hD := (density_pos hi (R := 2^(m (l n))) (by positivity)).ne'
    rw [div_div_div_cancel_right₀ hD, mul_div_mul_left _ _ (by positivity)]
  exact h6.not_gt hε

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Flat
end
