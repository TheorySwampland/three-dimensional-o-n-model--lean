module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Low.Form
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Cut

/-! The same choice of word labels gives a strict subtraction and a strict lower bound on its Gram form. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Low

open Filter
open Network.Flow.Cut (probe synth synth_apply expansion expansion_apply weighted)
open scoped Topology RealInnerProductSpace

variable {P E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {T : E →L[ℝ] E} {u : P → E} {a q : ℝ} {m : ℕ}

open Network.Flow.Cut (expansion_continuous Stable weighted_uniform)

theorem select (h : DenseRange u) {e : Fin m → E} {w : Fin m → ℝ}
    (ht : ‖T-expansion e w‖ < q) (he : Positive (matrix T a e)) :
    ∃ x : Fin m → P, ‖T-expansion (u ∘ x) w‖ < q ∧ Positive (matrix T a (u ∘ x)) := by
  have hc : Continuous fun z : Fin m → E => ‖T-expansion z w‖ :=
    (continuous_const.sub (expansion_continuous w)).norm
  have hd : Continuous fun z : Fin m → E => matrix T a z := by unfold matrix; fun_prop
  have hp : ∀ᶠ z in 𝓝 e, Positive (matrix T a z) :=
    (hd.tendsto e).eventually ((positive_open _).mem_nhds he)
  obtain ⟨δ,hδ,hb⟩ := Metric.mem_nhds_iff.mp
    (((hc.tendsto e).eventually (gt_mem_nhds ht)).and hp)
  have hi (j) : ∃ p, ‖u p-e j‖ ≤ δ/2 := by
    obtain ⟨_,⟨p,rfl⟩,h'⟩ := Metric.mem_closure_iff.mp (h (e j)) (δ/2) (half_pos hδ)
    rw [dist_comm,dist_eq_norm_sub] at h'
    exact ⟨p,h'.le⟩
  choose x hx using hi
  refine ⟨x,hb (show u ∘ x ∈ Metric.ball e δ from ?_)⟩
  rw [Metric.mem_ball,dist_eq_norm_sub]
  exact ((pi_norm_le_iff_of_nonneg (half_pos hδ).le).mpr hx).trans_lt (half_lt_self hδ)

variable {κ I : Type*} [Fintype κ] {H : I → Type}
    [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℝ (H i)]
    {l : Filter I} {r : ℝ} {A : ∀ i, H i →L[ℝ] H i} {v : ∀ i, P → H i}
    {c d : κ → P} {x : Fin m → P}

theorem positive (h : Stable l r A T v u c d) (hp : Positive (matrix T a (u ∘ x))) :
    ∀ᶠ i in l, Positive (matrix (A i) a (v i ∘ x)) := by
  have ht : Tendsto (fun i => matrix (A i) a (v i ∘ x)) l (𝓝 (matrix T a (u ∘ x))) := by
    refine tendsto_pi_nhds.mpr fun j => tendsto_pi_nhds.mpr fun k => ?_
    have he := (h.marked (x j) (x k)).point 0
    simp only [Network.Flow.Cut.Mark.chain_zero] at he
    exact he.sub ((h.pair (x j) (x k)).const_mul a)
  exact ht.eventually ((positive_open _).mem_nhds hp)

theorem probe_norm {z : Fin m → E} {f : ∀ i, Fin m → H i}
    (h : ∀ j, Tendsto (fun i => ⟪f i j,f i j⟫) l (𝓝 ⟪z j,z j⟫)) :
    ∃ M ≥ (0:ℝ), ∀ᶠ i in l, ‖probe (f i)‖ ≤ M := by
  let M := ‖fun j => ‖z j‖ + 1‖
  have ht : ∀ᶠ i in l, ∀ j, ‖f i j‖ < ‖z j‖ + 1 :=
    eventually_all.mpr fun j => (Network.Flow.Cut.norm_of_pair (h j)).eventually
      (gt_mem_nhds (lt_add_one _))
  refine ⟨M,norm_nonneg _,?_⟩
  filter_upwards [ht] with i hi
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun y =>
    Network.Flow.Cut.probe_le (mul_nonneg (norm_nonneg _) (norm_nonneg _)) fun j => ?_
  refine (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right
    ((hi j).le.trans ?_) (norm_nonneg _))
  exact (le_abs_self _).trans (norm_le_pi_norm (fun j => ‖z j‖ + 1) j)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Low
end
