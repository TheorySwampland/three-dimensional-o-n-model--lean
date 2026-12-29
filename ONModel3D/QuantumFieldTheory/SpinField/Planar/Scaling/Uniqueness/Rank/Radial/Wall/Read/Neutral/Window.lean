module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Spin.Tensor
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Expansion.Window.Approximate

/-! Choose one smoothing window for all colors of a point word.
The point readings then belong to the same closed space of invariant
tensors as the smoothed readings. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read.Symmetry

open Critical QFTInfra.Foundation QFTInfra.CFT
open Filter MeasureTheory Stress.Geometry
open Stress.Insertion.Radial (Space state Good state_smooth vector)
open Stress.Multiple.Expansion.Window
open scoped Topology ContDiff InnerProductSpace

variable {G : ScalarStressKernel 2 (Fin 2)} {Δ : ℝ} {n : ℕ} {f : Fin n → RealTest}

open Metric
open ConstructiveQFT.Model.Ising3D.ScalingLimit
  (unitBumpTest isUnitBumpAt_unitBumpTest configBump configBump_support
    configBump_mass configBump_integrable configBump_nonneg)

variable {x : Config 2 n} {r ε : ℝ}

private theorem simultaneous (hc : G.IsConformal (fun _ => Δ))
    (hx : Good x) (hε : 0 < ε) :
    ∃ f : Fin n → RealTest, Valid f ∧ ∀ l : Spin.Color n, dist (window G Δ l f) (state G Δ l x) < ε := by
  have he : ∀ᶠ y in 𝓝 x, ∀ l : Spin.Color n,
      dist (state G Δ l y) (state G Δ l x) < ε/2 := by
    refine eventually_all.mpr fun l => ?_
    exact Metric.tendsto_nhds.mp (state_smooth hc l hx).continuousAt.tendsto _ (half_pos hε)
  obtain ⟨r, hr, hb⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (inter_mem hx.eventually he)
  have hf := bump_valid hr (x := x) (fun y hy => (hb hy).1)
  refine ⟨_,hf,fun l => ?_⟩
  let w := configBump x r hr
  let v := state G Δ l x
  have hw : Integrable w := configBump_integrable x r hr
  have hm : ∫ y, w y = 1 := configBump_mass x r hr
  have ht : Integrable (fun y => w y • state G Δ l y) := integrable hc l hf
  rw [dist_eq_norm]
  change ‖(∫ y, w y • state G Δ l y) - v‖ < ε
  have hv : ∫ y, w y • v = v := by rw [integral_smul_const, hm, one_smul]
  rw [← hv, ← integral_sub ht (hw.smul_const v)]
  have hbound (y : Config 2 n) :
      ‖w y • state G Δ l y - w y • v‖ ≤ w y * (ε / 2) := by
    by_cases hy : w y = 0
    · simp [hy]
    have hdist : dist (state G Δ l y) v < ε / 2 :=
      (hb (configBump_support x r hr (Function.mem_support.mpr hy))).2 l
    have hp : 0 ≤ w y := configBump_nonneg x r hr y
    rw [dist_eq_norm] at hdist
    rw [← smul_sub, norm_smul, Real.norm_of_nonneg hp]
    exact mul_le_mul_of_nonneg_left hdist.le hp
  refine lt_of_le_of_lt (norm_integral_le_of_norm_le (hw.mul_const (ε / 2))
    (Eventually.of_forall hbound)) ?_
  rw [integral_mul_const, hm, one_mul]
  exact half_lt_self hε

theorem invariant_of_limit {l : Filter ℕ} [l.NeBot]
    {z : ℕ → Spin.Color n → ℝ} {c : Spin.Color n → ℝ}
    (h : ∀ k, Spin.Invariant (z k)) (hc : ∀ i, Tendsto (fun k => z k i) l (𝓝 (c i))) :
    Spin.Invariant c := by
  intro U i
  have hs := tendsto_finsetSum Finset.univ fun j _ => (hc j).const_mul (Spin.coefficient U i j)
  exact tendsto_nhds_unique (hc i) (hs.congr fun k => (h k U i).symm)

theorem point (hc : G.IsConformal (fun _ => Δ)) (v : Space G Δ)
    (hw : ∀ {m : ℕ} (g : Fin m → RealTest), Valid g →
      Spin.Invariant (fun i : Spin.Color m => ⟪v,window G Δ i g⟫_ℝ))
    (a : Stress.Insertion.Radial.Word) :
    Spin.Invariant (fun i : Spin.Color a.length => ⟪v,vector G Δ (Spin.recolor a i)⟫_ℝ) := by
  choose g hg ht using fun k : ℕ =>
    simultaneous hc a.good (show (0:ℝ) < 1/((k:ℝ)+1) by positivity)
  refine invariant_of_limit (l := atTop)
    (z := fun k i => ⟪v,window G Δ i (g k)⟫_ℝ) (fun k => hw _ (hg k)) fun i => ?_
  have he : Tendsto (fun k => window G Δ i (g k)) atTop (𝓝 (state G Δ i a.point)) := by
    refine tendsto_iff_dist_tendsto_zero.mpr ?_
    exact squeeze_zero (fun _ => dist_nonneg) (fun k => (ht k i).le)
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hs : state G Δ i a.point = vector G Δ (Spin.recolor a i) := by
    rw [Stress.Insertion.Radial.state,dite_eq_left a.good]
    rfl
  rw [hs] at he
  exact tendsto_const_nhds.inner he


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read.Symmetry
end
