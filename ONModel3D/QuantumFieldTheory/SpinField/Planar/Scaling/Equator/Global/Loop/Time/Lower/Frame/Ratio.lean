module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Frame.Inheritance
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Frame.Character
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Contact.Frame.Cross
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Rectangle.Frame.Five

/-! The five-hole comparison fixes the ratio of the interior phases. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower

namespace Frame

open Set MeasureTheory ProbabilityTheory Filter
open Recovery.Plane.Arm.Product (Chart Refinement joint)
open scoped Classical

variable {C X A Y : Type*} [MeasurableSpace C] [MeasurableSpace X]
    [MeasurableSpace A] [MeasurableSpace Y] [StandardBorelSpace X]
    {q : Chart (Fin 4) C X} {p : Chart (Fin 5) A Y}

variable (r : Refinement q p parts) {f : C → Phase}

/-- The phase formerly attached to the large square. -/
def core (f : C → Phase) (z : A × Y × Y) : Circle :=
  f (r.base z.1) 0 (middle r z.1 z.2.1 z.2.2)

theorem measurable_core (hf : Measurable f) : Measurable (core r f) :=
  (measurable_from_prod_countable_left (f := fun w : Phase × ℕ => w.1 0 w.2)
    (fun i => (measurable_pi_apply i).comp (measurable_pi_apply 0))).comp
      ((hf.comp (r.measurable_base.comp measurable_fst)).prodMk (measurable_middle r))

private theorem measurable_evaluate (a : A) :
    MeasurableSet (evaluate (table q (r.base a)) (middle r a)
      (rim r 1 a) (rim r 2 a) (rim r 3 a)) := by
  have hm : Measurable (fun x => numbers q (r.base a) (r.map (a,x)).2) :=
    (measurable_numbers q).comp (r.measurable_map.comp (measurable_const.prodMk measurable_id))
  simp_rw [refined_numbers] at hm
  exact (measurableSet_singleton true).preimage
    ((measurable_of_countable (table q (r.base a))).comp hm)

/-- Pairing with the left or the top exterior hole forces the same
multiplicative rectangle law for the two interior coordinates. -/
theorem cross_ratio (h : Sections q) (high : Bool) (hs : p.Slices (splitPair high))
    (hf : Admissible q f) :
    ∀ᵐ a ∂p.base, ∀ᵐ x ∂p.slot 0 a, ∀ᵐ x' ∂p.slot 0 a,
      ∀ᵐ y ∂p.slot 1 a, ∀ᵐ y' ∂p.slot 1 a,
        core r f (a,x,y) * (core r f (a,x',y))⁻¹ =
          core r f (a,x,y') * (core r f (a,x',y'))⁻¹ := by
  filter_upwards [refined_regular r h,refined_table r h,hs,middle_visible r,
    rim_visible r 1 2 rfl,rim_visible r 2 3 rfl,rim_visible r 3 4 rfl]
    with a hr ht hslice hp hA hC hD
  let P := fun i => p.slot i a
  let S := Prod.mk a ⁻¹' p.event
  let T := evaluate (table q (r.base a)) (middle r a) (rim r 1 a) (rim r 2 a) (rim r 3 a)
  have hS : MeasurableSet S := p.measurable.preimage (measurable_const.prodMk measurable_id)
  have he : S =ᵐ[Measure.pi P] T := by
    filter_upwards [ht] with x hx
    rw [refined_numbers] at hx
    exact hx
  have ht' (I : Set (Fin 5)) (j : Fintype I) :
      @Measure.pi I (fun _ => Y) j _ (fun i : I => P i.val) = p.rows I a := by
    rw [p.rows_apply]
    congr 1
    exact Subsingleton.elim _ _
  have hx := five (P := P) (I := splitPair high) hS (measurable_evaluate r a) he (by
    rw [ht' (splitPair high)ᶜ,ht' (splitPair high)]
    exact hslice)
  filter_upwards [hx,double_lift (P 0) (P 1) hp] with x hx' hx₁
  filter_upwards [hx',hx₁] with x' hy hx₂
  filter_upwards [hy,hx₂] with y hy' hy₁
  filter_upwards [hy',hy₁] with y' hrect hpos
  obtain ⟨h₀₀,h₀₁,h₁₀,h₁₁⟩ := hpos
  exact cross_of_splice hr.complete (hf.respects (r.base a)) high P
    (middle r a) (rim r 1 a) (rim r 2 a) (rim r 3 a) x x' y y'
    ⟨_,h₀₀⟩ ⟨_,h₀₁⟩ ⟨_,h₁₀⟩ ⟨_,h₁₁⟩ rfl rfl rfl rfl hA hC hD hrect

end Frame

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower
end
