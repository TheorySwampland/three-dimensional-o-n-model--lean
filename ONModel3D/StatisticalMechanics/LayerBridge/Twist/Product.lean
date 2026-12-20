module

public import ONModel3D.StatisticalMechanics.LayerBridge.Twist.Factor
public import ONModel3D.StatisticalMechanics.LayerBridge.Twist.Test

/-! Normalized tests on disjoint components, with either free angles
or one independent common boundary angle per component,
os/vector/bridge.md, lines 50–61. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Twist

open MeasureTheory PhaseDiagram

variable {I K : Type} [Fintype I] [Fintype K] [DecidableEq I]
  {D : K → Finset I} {W F : K → (I → Circle) → ℝ}

theorem conditional_congr (T : Finset I) (P G : (I → Circle) → ℝ) {a b : I → Circle}
    (he : ∀ i ∈ T, a i = b i) : conditional T P G a = conditional T P G b := by
  rw [conditional, conditional, pinned_congr T _ he, pinned_congr T P he]

variable (hd : Pairwise (fun k l => Disjoint (D k) (D l)))
  (hw : ∀ k, Continuous (W k)) (hf : ∀ k, Continuous (F k))
  (dw : ∀ k z w, (∀ i ∈ D k, z i = w i) → W k z = W k w)
  (df : ∀ k z w, (∀ i ∈ D k, z i = w i) → F k z = F k w)

include hd hw hf dw df

theorem average_prod :
    average (fun z => ∏ k, W k z) (fun z => ∏ k, F k z) =
      ∏ k, average (W k) (F k) := by
  have h := integral_independent_prod hd (fun k => (hf k).fun_mul (hw k))
    (fun k z w he => congrArg₂ (· * ·) (df k z w he) (dw k z w he))
  simp only [average, Finset.prod_div_distrib, ← Finset.prod_mul_distrib,
    integral_independent_prod hd hw dw, h]

theorem conditional_prod (T : Finset I) (a : I → Circle) :
    conditional T (fun z => ∏ k, W k z) (fun z => ∏ k, F k z) a =
      ∏ k, conditional (T ∩ D k) (W k) (F k) a := by
  have h := pinned_independent_prod hd (fun k => (hf k).fun_mul (hw k))
    (fun k z w he => congrArg₂ (· * ·) (df k z w he) (dw k z w he)) T a
  simp only [conditional, Finset.prod_div_distrib, ← Finset.prod_mul_distrib,
    pinned_independent_prod hd hw dw T a, h]

theorem connected_prod (hp : ∀ k z, 0 < W k z) {T : Finset I}
    (r : I → K) (hr : ∀ k, ∀ x ∈ T ∩ D k, r x = k) :
    connected T (fun z => ∏ k, W k z) (fun z => ∏ k, F k z) r =
      ∏ k, ∫ a : Circle, conditional (T ∩ D k) (W k) (F k) (fun _ => a) ∂XY.uniform := by
  let G (k : K) (a : Circle) := conditional (T ∩ D k) (W k) (F k) (fun _ => a)
  have hc (k : K) : Continuous (G k) :=
    (continuous_conditional _ (hw k) (hp k) (hf k)).comp (continuous_pi fun _ => continuous_id)
  refine Eq.trans ?_ (integral_coordinates G hc)
  refine integral_congr_ae (ae_of_all _ fun a => ?_)
  refine (conditional_prod hd hw hf dw df T (a ∘ r)).trans (Finset.prod_congr rfl fun k _ => ?_)
  exact conditional_congr _ _ _ (fun i hi => congrArg a (hr k i hi))

end QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Twist
