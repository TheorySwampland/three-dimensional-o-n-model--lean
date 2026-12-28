module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Smoothing.Mirror.Pattern.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Smoothing.Mirror.Pattern.Graph
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Smoothing.Mirror.Pin.Control
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Smoothing.Mirror.Pin.Gather

/-! A quarter-turn comparison for unsigned records suffices after
arbitrary active signs have been restored on both ends. The number
of labels enters only through the separate end factors. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Smoothing.Mirror.Pattern

theorem of_control (hc : Pin.Control) : Bound := by
  intro V E _ _ _ S T K L K' L' x y J δ f g h k F G
    hd hs hJ hδS hδT hδ hδ' ho hf hg hh hk hF he hG he' a b
  obtain ⟨c,hc'⟩ := hδS
  obtain ⟨d,hd'⟩ := hδT
  have hq : Corners S T c d (error S T x y J a b f g h k)
      (side S x y J a f g) (side T x y J b h k) (11 * Real.exp 11 * δ) := by
    intro m n t r hm hn ht hr p q
    rw [reassign,weight_route,weight_route,mul_assoc (11 * Real.exp 11 * δ)]
    refine (cost S T x y J a b (m ∘ f) (n ∘ g) (t ∘ h) (r ∘ k) c d p q).trans ?_
    have hu := hc (f := m ∘ f) (g := n ∘ g) (h := t ∘ h) (k := r ∘ k) hd hs hJ hδ ho
      ⟨c,hc'⟩ ⟨d,hd'⟩ (fun i hi => hm _ (hf i hi)) (fun i hi => hn _ (hg i hi))
      (fun i hi => ht _ (hh i hi)) (fun i hi => hr _ (hk i hi)) hc' hc' hd' hd' a b
    have hv := Pin.linear_cost hδ hδ'
    rw [mul_one] at hv
    exact hu.trans (mul_le_mul_of_nonneg_right hv (mul_pos (Pin.mass_pos ..) (Pin.mass_pos ..)).le)
  rw [← test_error]
  exact hq.bound hc' hd' (by positivity)
    (side_nonneg S x y J a f g) (side_nonneg T x y J b h k) hF he hG he'

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Smoothing.Mirror.Pattern
