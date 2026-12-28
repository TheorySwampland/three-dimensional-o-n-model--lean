module

public import ONModel3D.StatisticalMechanics.LayerBridge.Twist.Test

/-! A free common angle dominates an unmodified graph at an aligned observation.
After wiring, any bond whose two ends are wired contributes only a constant. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.WallGate.Tube

open StatisticalMechanics StatisticalMechanics.PhaseDiagram StatisticalMechanics.LayerBridge
open LayerBridge.Twist MeasureTheory Filter
open scoped Topology

variable {I E : Type} [Fintype I] [DecidableEq I] [Fintype E]
  {S T : Finset I} {x y : E → I} {J L : E → ℝ}

theorem wired_eq_div (S T : Finset I) (x y : E → I) (J : E → ℝ) (a : I → Circle) :
    wired S T (graphWeight x y J) (fun _ => ()) a =
      wiredMass S T (graphWeight x y J) (fun _ => ()) a / pinned T (graphWeight x y J) 1 := by
  unfold wired wiredMass given
  simp only [Function.comp_def, pinned_graph_const, integral_div]

private theorem integral_wired_one (hd : Disjoint S T) {W : (I → Circle) → ℝ}
    (hW : Continuous W) (hp : ∀ z, 0 < W z) :
    (∫ z, wired S T W (fun _ => ()) z ∂XY.product I) = 1 := by
  have h := integral_wired hd hW hp (continuous_const (y := (1 : ℝ)))
    (fun _ _ _ => rfl) (fun _ => ())
  simp only [one_mul, connected, conditional] at h
  simp only [div_self (pinned_pos T hW hp _).ne', integral_const,
    probReal_univ, one_smul] at h
  exact h

/-- The aligned marginal increases when T is wired to a single free angle. -/
theorem marginal_le_wired (hd : Disjoint S T) (hJ : 0 ≤ J) :
    marginal S (graphWeight x y J) 1 ≤ wired S T (graphWeight x y J) (fun _ => ()) 1 := by
  let W := graphWeight x y J
  have hw : Continuous W := continuous_graphWeight _ _ _
  have hp : ∀ z, 0 < W z := graphWeight_pos _ _ _
  let f := wired S T W (fun _ => ())
  have hf : Continuous f := continuous_wired _ _ hw hp _
  have hr (a : I → Circle) : f a * pinned S W 1 ≤ f 1 * pinned S W a := by
    unfold f W
    rw [wired_eq_div, wired_eq_div, div_mul_eq_mul_div, div_mul_eq_mul_div]
    apply div_le_div_of_nonneg_right _ (pinned_pos T hw hp 1).le
    rw [graphWeight_eq]
    exact wired_ratio hd _ _ hJ a
  have hi := integral_mono
    ((hf.mul continuous_const).integrable_of_hasCompactSupport
      (μ := XY.product I) (.of_compactSpace _))
    ((continuous_const.mul (continuous_pinned S hw)).integrable_of_hasCompactSupport
      (.of_compactSpace _)) hr
  simp only [Pi.mul_apply] at hi
  rw [integral_mul_const, integral_const_mul, show (∫ z, f z ∂XY.product I) = 1 from
    integral_wired_one hd hw hp, one_mul, integral_pinned_one S hw] at hi
  exact (div_le_iff₀ (total_pos hw hp)).mpr hi

/-- Deleting arbitrary couplings supported on T has no effect once T is wired. -/
theorem wired_delete (hd : Disjoint S T)
    (hcut : ∀ e, L e ≠ J e → x e ∈ T ∧ y e ∈ T) (a : I → Circle) :
    wired S T (graphWeight x y J) (fun _ => ()) a =
      wired S T (graphWeight x y L) (fun _ => ()) a := by
  have hs : S ⊆ Tᶜ := by
    intro i hi
    exact Finset.mem_compl.mpr (Finset.disjoint_left.mp hd hi)
  have he (e : E) (h : x e ∈ Tᶜ ∨ y e ∈ Tᶜ) : L e = J e := by
    by_contra hn
    obtain ⟨ha, hb⟩ := hcut e hn
    exact h.elim (fun h => Finset.mem_compl.mp h ha) (fun h => Finset.mem_compl.mp h hb)
  exact integral_congr_ae (ae_of_all _ fun _ =>
    given_graph x y hs disjoint_compl_left J L (fun _ _ => by simp) he a _)

/-- Comparison at an arbitrary observation from the free-angle cost on the retained graph. -/
theorem marginal_le_of_wired (hd : Disjoint S T) (hL : 0 ≤ L) (hJ : L ≤ J)
    (hcut : ∀ e, L e ≠ J e → x e ∈ T ∧ y e ∈ T) {C : ℝ}
    (hcost : wired S T (graphWeight x y L) (fun _ => ()) 1 ≤ C * marginal S (graphWeight x y L) 1)
    (a : I → Circle) :
    marginal S (graphWeight x y J) a ≤ C * marginal S (graphWeight x y L) a := by
  have ha := (marginal_le_wired (x := x) (y := y) hd (hL.trans hJ)).trans_eq
    (wired_delete hd hcut 1)
  have hm := marginal_pos S (continuous_graphWeight x y L) (graphWeight_pos _ _ _) 1
  have hp := marginal_pos S (continuous_graphWeight x y L) (graphWeight_pos _ _ _) a
  apply le_of_mul_le_mul_right _ hm
  have hr := marginal_ratio S (edgeCharge x y) hL hJ a
  rw [← graphWeight_eq, ← graphWeight_eq] at hr
  refine hr.trans ((mul_le_mul_of_nonneg_right (ha.trans hcost) hp.le).trans_eq ?_)
  exact mul_right_comm _ _ _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.WallGate.Tube
end
