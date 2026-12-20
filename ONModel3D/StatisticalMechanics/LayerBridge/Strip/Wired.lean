module

public import ONModel3D.StatisticalMechanics.LayerBridge.Strip.Boundary
public import ONModel3D.StatisticalMechanics.LayerBridge.Strip.Phase
public import ONModel3D.StatisticalMechanics.LayerBridge.Strip.Free
public import ONModel3D.StatisticalMechanics.LayerBridge.Twist.Test

/-! The wired angular law is the uniform average of the induced graph
conditioned on a common collar angle, os/vector/bridge.md, lines 21–26
and 52–59. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Strip

open MeasureTheory PhaseDiagram
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical

variable {T : Type} [AddCommGroup T] [Fintype T] [DecidableEq T]
  {p : Site →+ T} {D Q : Finset Site}

theorem induced_conditional (hp : Set.InjOn p (neighborhood Q : Set Site))
    (h : neighborhood D ⊆ Q) (β : ℝ) (ρ : T → ℝ) (a : Circle) (F : C(↥D → Circle, ℝ)) :
    Twist.conditional ((Q \ D).image p)
        (Twist.graphWeight Prod.fst (torusTarget p) (induced β p ρ Q))
        (fun z => F (fun x => z (p x.val))) (fun _ => a) =
      XY.angleAverage (XY.bondCharge D) (Amplitude.coupling β D (fun x => ρ (p x)))
        (XY.bondPhase D (fun _ => XY.point.symm a)) F := by
  have hQ := hp.mono (subset_neighborhood Q)
  have hD := (subset_neighborhood D).trans h
  have hi : Set.InjOn p (D : Set Site) := hQ.mono hD
  have hfix (z : T → Circle) :
      (fun x : ↥D => Twist.fixAngles ((Q \ D).image p) (fun _ => a) z (p x.val)) =
        (fun x : ↥D => z (p x.val)) := by
    funext x
    apply ite_eq_right
    intro he
    obtain ⟨y, hy, hyx⟩ := Finset.mem_image.mp he
    obtain ⟨hyQ, hyD⟩ := Finset.mem_sdiff.mp hy
    exact hyD (hQ hyQ (hD x.property) hyx ▸ x.property)
  obtain ⟨c, hc, hw⟩ := induced_boundary hp h β ρ a
  let w : C(↥D → Circle, ℝ) :=
    ⟨XY.angleWeight (XY.bondCharge D) (Amplitude.coupling β D (fun x => ρ (p x)))
      (XY.bondPhase D (fun _ => XY.point.symm a)), XY.continuous_angleWeight _ _ _⟩
  simp only [Twist.conditional, Twist.pinned, hfix, hw, ← mul_assoc, integral_mul_const]
  rw [mul_div_mul_right _ _ hc.ne']
  exact congrArg₂ (· / ·) (integral_chart hi (F * w)) (integral_chart hi w)

theorem induced_conditional_average {N : ℕ+} {i j : Fin N}
    (hp : Set.InjOn p (neighborhood Q : Set Site)) (h : neighborhood D ⊆ Q)
    (hij : i ≠ j) (β : ℝ) (ρ : T → ℝ) (U : Activation.Record i j)
    (he : ∀ x ∈ neighborhood D, Amplitude.length U x = ρ (p x)) (F : C(↥D → Circle, ℝ)) :
    (∫ a : Circle, Twist.conditional ((Q \ D).image p)
        (Twist.graphWeight Prod.fst (torusTarget p) (induced β p ρ Q))
        (fun z => F (fun x => z (p x.val))) (fun _ => a) ∂XY.uniform) =
      ∫ u, F u * (Separation.wiredAngles hij β D).density U u ∂XY.product (↥D) := by
  rw [← integral_wiredAngles, coupling_congr β (τ := fun x => ρ (p x)) he]
  exact integral_congr_ae (ae_of_all _ fun a => induced_conditional hp h β ρ a F)

end QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Strip
end
