module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Mixed
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Prediction.Path.Result

/-! Pass the mixed comparison to the radial walk. Reversing one
of the probes gives an absolute estimate before any averaging. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge

open NonGaussian.Bridge NonGaussian.Bridge.Prediction
open NonGaussian.Bridge.Prediction.Path
open Filter MeasureTheory
open scoped Topology ENNReal
open NonGaussian.Bridge.Prediction.Clone (values)
variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I]
    {g : NonGaussian.Bridge.Graph I E}
    {U D : I → (I → ℝ) → ℝ} {ε : ℝ} {b : I}
    {Z : (I → ℝ) → ℝ} {h : I → ℂ}

theorem contrast_limit (g : NonGaussian.Bridge.Graph I E) (h : I → ℂ) (a b : I) (w v : ℂ) :
    Tendsto (fun m => contrast (values g.jump h m (fun _ => m)) a b w v) atTop
      (𝓝 (contrast (Clone.sum g.jump h (Clone.circle 1)) a b w v)) := by
  have ht (c : ℂ) p q := Complex.continuous_re.continuousAt.tendsto.comp
    ((full_values g h p q).const_mul c)
  exact ((Complex.continuous_re.continuousAt.tendsto.comp (full_values g h 0 0)).mul
    ((ht _ _ _).add (ht _ _ _))).sub (((ht _ _ _).const_mul 2).mul (ht _ _ _))

theorem majorant_bound (u : Upper g (Walk.stop b Z) U D ε)
    (hs : ∀ i j, g.jump i j = g.jump j i) (he : 0 < ε)
    (hz : Represents g h Z) (hp : 0 < Z 1) (a : I) (w v : ℂ) (hw : ‖w‖ = 1) (hv : ‖v‖ = 1) :
    contrast (Clone.sum g.jump h (Clone.circle 1)) a b w v ≤ Z 1 * U a 1 := by
  have ht : Tendsto (fun m => Clone.zero (values g.jump h m (fun _ => m))) atTop (𝓝 (Z 1)) := by
    rw [← hz 1 zero_le_one le_rfl]
    exact Complex.continuous_re.continuousAt.tendsto.comp (full_values g h 0 0)
  refine le_of_tendsto_of_tendsto (contrast_limit g h a b w v) (ht.mul_const (U a 1)) ?_
  filter_upwards [u.majorant he hz,Clone.eventual_factors g.jump_nonneg hs,
    eventually_gt_atTop (0:ℕ), ht.eventually (lt_mem_nhds hp)] with m hm hc hm' hf
  have hu := mixed_bound hm (Clone.dressed_nonneg g.jump_nonneg m) hm' hc a w v hw hv hf
  have h₁ : mesh m (fun _ : I => m) = 1 := funext fun _ =>
    div_self (by positivity : (m:ℝ) ≠ 0)
  rw [h₁] at hu
  exact hu

theorem directed (hs : ∀ i j, g.jump i j = g.jump j i)
    (hz : Represents g h Z) (hc : Continuous Z) (hp : ∀ q, 0 ≤ q → q ≤ 1 → 0 < Z q)
    (a b : I) (w v : ℂ) (hw : ‖w‖ = 1) (hv : ‖v‖ = 1) :
    ENNReal.ofReal (contrast (Clone.sum g.jump h (Clone.circle 1)) a b w v / Z 1) ≤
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
    ENNReal.ofReal_le_ofReal ((div_le_iff₀' h₁).mpr (majorant_bound hu hs he hz h₁ a w v hw hv))

theorem plane_abs (hs : ∀ i j, g.jump i j = g.jump j i)
    (hz : Represents g h Z) (hc : Continuous Z) (hp : ∀ q, 0 ≤ q → q ≤ 1 → 0 < Z q)
    (a b : I) (w v : ℂ) (hw : ‖w‖ = 1) (hv : ‖v‖ = 1) :
    ENNReal.ofReal |contrast (Clone.sum g.jump h (Clone.circle 1)) a b w v / Z 1| ≤
      Walk.integral g (Walk.stop b Z) a (initial 1) := by
  rcases le_total 0 (contrast (Clone.sum g.jump h (Clone.circle 1)) a b w v / Z 1) with hv'|hv'
  · rw [abs_of_nonneg hv']
    exact directed hs hz hc hp a b w v hw hv
  rw [abs_of_nonpos hv', ← neg_div, ← contrast_neg]
  exact directed hs hz hc hp a b (-w) v ((norm_neg w).trans hw) hv

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge
