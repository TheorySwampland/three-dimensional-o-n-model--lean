module

public import ONModel3D.StatisticalMechanics.LayerBridge.Strip.Wired

/-! Translate each periodic window and its pinned collar back to the original
chart, os/vector/bridge.md, lines 21–34 and 52–59. -/

@[expose] public section
namespace QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Strip

open MeasureTheory PhaseDiagram Twist

variable {T : Type} [AddCommGroup T]

def slide {A : Type*} (a : T) (z : T → A) (x : T) : A := z (a + x)

theorem integral_slide [Fintype T] (a : T) (G : (T → Circle) → ℝ) :
    (∫ z, G (slide a z) ∂XY.product T) = ∫ z, G z ∂XY.product T := by
  let e := Equiv.addLeft a
  have hp := measurePreserving_piCongrLeft (fun _ : T => XY.uniform) e.symm
  refine Eq.trans ?_ (hp.integral_comp' G)
  refine integral_congr_ae (ae_of_all _ fun z => congrArg G ?_)
  funext x
  change z (e x) = _
  simpa using (MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ => Circle)
    e.symm z (e x)).symm

variable [DecidableEq T]

theorem mem_image_move (p : Site →+ T) (a : Site) (D : Finset Site) (x : T) :
    p a + x ∈ (move a D).image p ↔ x ∈ D.image p := by
  constructor
  · intro h
    obtain ⟨y, hy, he⟩ := Finset.mem_image.mp h
    obtain ⟨z, hz, rfl⟩ := Finset.mem_map.mp hy
    change p (a + z) = p a + x at he
    rw [map_add] at he
    exact Finset.mem_image.mpr ⟨z, hz, add_left_cancel he⟩
  · intro h
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp h
    exact Finset.mem_image.mpr ⟨a + z, (mem_move a z).mpr hz, map_add p a z⟩

theorem slide_fixAngles (p : Site →+ T) (a : Site) (S : Finset Site)
    (b : Circle) (z : T → Circle) :
    slide (p a) (fixAngles ((move a S).image p) (fun _ => b) z) =
      fixAngles (S.image p) (fun _ => b) (slide (p a) z) := by
  funext x
  simp only [slide, fixAngles, mem_image_move]

variable [Fintype T]

theorem induced_slide (p : Site →+ T) (a : Site) (D : Finset Site) (β : ℝ)
    (ρ : T → ℝ) (z : T → Circle) :
    graphWeight Prod.fst (torusTarget p) (induced β p ρ (move a D)) z =
      graphWeight Prod.fst (torusTarget p) (induced β p (slide (p a) ρ) D) (slide (p a) z) := by
  let e := Equiv.prodCongr (Equiv.addLeft (p a)) (Equiv.refl (Fin 3))
  rw [graphWeight, graphWeight, ← Equiv.sum_comp e]
  apply congrArg Real.exp
  refine Finset.sum_congr rfl fun i _ => ?_
  have ht : torusTarget p (e i) = p a + torusTarget p i := add_assoc _ _ _
  simp only [induced, coupling, ht, show (e i).1 = p a + i.1 from rfl, mem_image_move, slide]

theorem average_slide (p : Site →+ T) (a : Site) (D : Finset Site) (β : ℝ)
    (ρ : T → ℝ) (F : (T → Circle) → ℝ) :
    Twist.average (graphWeight Prod.fst (torusTarget p) (induced β p ρ (move a D)))
        (fun z => F (slide (p a) z)) =
      Twist.average (graphWeight Prod.fst (torusTarget p) (induced β p (slide (p a) ρ) D)) F := by
  let W := graphWeight Prod.fst (torusTarget p) (induced β p (slide (p a) ρ) D)
  simp only [Twist.average, induced_slide]
  exact congrArg₂ (· / ·) (integral_slide (p a) (fun z => F z * W z)) (integral_slide (p a) W)

theorem conditional_slide (p : Site →+ T) (a : Site) (D : Finset Site) (β : ℝ)
    (ρ : T → ℝ) (F : (T → Circle) → ℝ) (S : Finset Site) (b : Circle) :
    conditional ((move a S).image p)
        (graphWeight Prod.fst (torusTarget p) (induced β p ρ (move a D)))
        (fun z => F (slide (p a) z)) (fun _ => b) =
      conditional (S.image p)
        (graphWeight Prod.fst (torusTarget p) (induced β p (slide (p a) ρ) D)) F (fun _ => b) := by
  let W := graphWeight Prod.fst (torusTarget p) (induced β p (slide (p a) ρ) D)
  let y := fixAngles (S.image p) (fun _ => b)
  simp only [conditional, pinned, induced_slide, slide_fixAngles]
  exact congrArg₂ (· / ·) (integral_slide (p a) (fun z => F (y z) * W (y z)))
    (integral_slide (p a) (fun z => W (y z)))

end QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Strip
end
