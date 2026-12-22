module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Prediction.Path.Majorant

/-! The two-probe comparison after the radial limit, with the
right side now the original walk integral. The coefficient for a
real spin coordinate is half of the two oriented insertions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Prediction.Path

open Filter MeasureTheory
open scoped Topology ENNReal
variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I]
    {g : Bridge.Graph I E} {T F H : I → (I → ℝ) → ℝ} {q : I → ℝ}
open Clone (below single values)
variable {U D : I → (I → ℝ) → ℝ} {ε : ℝ} {b : I}
    {Z : (I → ℝ) → ℝ} {h : I → ℂ}

theorem full_values (g : Bridge.Graph I E) (h : I → ℂ) (p q : I → ℕ) :
    Tendsto (fun m => values g.jump h m (fun _ => m) p q) atTop
      (𝓝 (Clone.sum g.jump h (Clone.circle 1) p q)) := by
  refine Clone.values_limit g.jump_nonneg h tendsto_id
    (Eventually.of_forall fun _ _ => le_rfl) (fun i => ?_) p q
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℕ)] with m hm
  exact (div_self (by positivity : (m:ℝ) ≠ 0)).symm

theorem full_fluctuation (g : Bridge.Graph I E) (h : I → ℂ) (a b : I) (v : ℂ) :
    Tendsto (fun m => Clone.fluctuation (values g.jump h m (fun _ => m)) a b v) atTop
      (𝓝 (Clone.fluctuation (Clone.sum g.jump h (Clone.circle 1)) a b v)) := by
  have ht (c : ℂ) p q := Complex.continuous_re.continuousAt.tendsto.comp
    ((full_values g h p q).const_mul c)
  exact ((Complex.continuous_re.continuousAt.tendsto.comp (full_values g h 0 0)).mul
    ((ht _ _ _).add (ht _ _ _))).sub (((ht _ _ _).const_mul 2).mul (ht _ _ _))

theorem Upper.fluctuation (u : Upper g (Walk.stop b Z) U D ε)
    (hs : ∀ i j, g.jump i j = g.jump j i) (he : 0 < ε)
    (hz : Represents g h Z) (hp : 0 < Z 1) (a : I) (v : ℂ) (hv : ‖v‖ = 1) :
    Clone.fluctuation (Clone.sum g.jump h (Clone.circle 1)) a b v ≤ Z 1 * U a 1 := by
  have ht : Tendsto (fun m => Clone.zero (values g.jump h m (fun _ => m))) atTop (𝓝 (Z 1)) := by
    rw [← hz 1 zero_le_one le_rfl]
    exact Complex.continuous_re.continuousAt.tendsto.comp (full_values g h 0 0)
  refine le_of_tendsto_of_tendsto (full_fluctuation g h a b v) (ht.mul_const (U a 1)) ?_
  filter_upwards [u.majorant he hz,Clone.eventual_factors g.jump_nonneg hs,
    eventually_gt_atTop (0:ℕ), ht.eventually (lt_mem_nhds hp)] with m hm hc hm' hf
  have hu := Clone.finite_bound hm (Clone.dressed_nonneg g.jump_nonneg m) hm' hc a v hv hf
  have h₁ : mesh m (fun _ : I => m) = 1 := funext fun _ =>
    div_self (by positivity : (m:ℝ) ≠ 0)
  rw [h₁] at hu
  exact hu

theorem plane (hs : ∀ i j, g.jump i j = g.jump j i)
    (hz : Represents g h Z) (hc : Continuous Z) (hp : ∀ q, 0 ≤ q → q ≤ 1 → 0 < Z q)
    (a b : I) (v : ℂ) (hv : ‖v‖ = 1) :
    ENNReal.ofReal (Clone.fluctuation (Clone.sum g.jump h (Clone.circle 1)) a b v / Z 1) ≤
      Walk.integral g (Walk.stop b Z) a (initial 1) := by
  have ht : Regular (Walk.stop b Z) := by
    refine ⟨Walk.stop_continuous _ hc,?_⟩
    intro i q h₀ h₁
    rw [Walk.stop]
    split
    · exact (hp q h₀ h₁).le
    exact le_rfl
  have h₁ := hp 1 zero_le_one le_rfl
  exact compare ht a fun _ _ _ he hu =>
    ENNReal.ofReal_le_ofReal ((div_le_iff₀' h₁).mpr (hu.fluctuation hs he hz h₁ a v hv))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Prediction.Path
end
