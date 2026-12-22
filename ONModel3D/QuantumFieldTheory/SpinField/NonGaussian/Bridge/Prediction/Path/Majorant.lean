module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Prediction.Path.Mesh

/-! The finite path recursion is an Euler step for the continuous
holding equation. The strict inequality is uniform over all label
counts for the fixed graph, including depleted vertices. -/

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

def Represents (g : Bridge.Graph I E) (h : I → ℂ) (Z : (I → ℝ) → ℝ) :=
  ∀ q : I → ℝ, 0 ≤ q → q ≤ 1 →
    Clone.zero (Clone.sum g.jump h (Clone.circle q)) = Z q

def current (g : Bridge.Graph I E) (h : I → ℂ) (b i : I) (U : I → (I → ℝ) → ℝ)
    (m : ℕ) (n : I → ℕ) :=
  (if i = b then Clone.zero (values g.jump h m n) else 0) +
    ∑ j, Clone.dressed g.jump m i j * U j (mesh m n)

theorem current_limit (hz : Represents g h Z) (hu : ∀ i, Continuous (U i))
    (i : I) {M : ℕ → ℕ} {N : ℕ → I → ℕ} (hm : Tendsto M atTop atTop)
    (hn : ∀ k, below (M k) (N k)) (hq : q ∈ Set.Icc (0:I → ℝ) 1)
    (hr : Tendsto (fun k => mesh (M k) (N k)) atTop (𝓝 q)) :
    Tendsto (fun k => current g h b i U (M k) (N k)) atTop
      (𝓝 (rate g (Walk.stop b Z) U i q)) := by
  have hf := Clone.values_limit g.jump_nonneg h hm (n := N)
    (Eventually.of_forall hn) (r := q) (fun j => tendsto_pi_nhds.mp hr j) 0 0
  have hs : Tendsto (fun k => Clone.zero (values g.jump h (M k) (N k))) atTop (𝓝 (Z q)) := by
    rw [← hz q hq.1 hq.2]
    exact Complex.continuous_re.continuousAt.tendsto.comp hf
  refine Tendsto.add ?_ (tendsto_finsetSum Finset.univ fun j _ =>
    (((tendsto_pi_nhds.mp (tendsto_pi_nhds.mp (Clone.dressed_limit g.jump_nonneg) i) j).comp hm).mul
      ((hu j).continuousAt.tendsto.comp hr)))
  by_cases he : i = b
  · simpa only [Walk.stop,he,ite_true] using hs
  simp only [Walk.stop,ite_eq_right he]
  exact tendsto_const_nhds

theorem Upper.majorant (u : Upper g (Walk.stop b Z) U D ε)
    (he : 0 < ε) (hz : Represents g h Z) :
    ∀ᶠ m : ℕ in atTop,
      Clone.Majorant m (Clone.dressed g.jump m) (Clone.shifted g.jump h m) b
        (fun n i => U i (mesh m n)) := by
  have hc : ∀ᶠ m : ℕ in atTop, ∀ i n, below m n → ∀ y ∈ Set.Icc (mesh m n i)
      (mesh m n i+(m:ℝ)⁻¹), current g h b i U m n ≤ D i (Function.update (mesh m n) i y) := by
    refine eventually_all.mpr fun i => mesh_compare (u.cont i) _ i ?_
    intro M N r hm hn hr hl
    exact ⟨_,lt_of_lt_of_le (lt_add_of_pos_right _ he) (u.gap i r hr.1 hr.2),
      current_limit hz u.reg.1 i hm hn hr hl⟩
  filter_upwards [hc] with m hc
  refine ⟨fun n hn i _ => u.reg.2 _ _ (mesh_inside hn).1 (mesh_inside hn).2,?_⟩
  intro n i hn
  let r := mesh m n
  have ha : r i ≤ r i + (m:ℝ)⁻¹ := le_add_of_nonneg_right (by positivity)
  have hh := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) ha
    intervalIntegrable_const ((along (u.cont i) i r).intervalIntegrable ..)
    (hc i n (below_drop hn))
  rw [intervalIntegral.integral_const,add_sub_cancel_left,smul_eq_mul,← div_eq_inv_mul,
    ← u.change,Function.update_eq_self] at hh
  rw [mesh_add]
  exact (le_sub_iff_add_le'.mp hh)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Prediction.Path
end
