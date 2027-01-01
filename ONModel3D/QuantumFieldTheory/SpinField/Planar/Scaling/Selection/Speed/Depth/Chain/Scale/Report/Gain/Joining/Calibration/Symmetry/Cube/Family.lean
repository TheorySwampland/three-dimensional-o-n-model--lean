module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Symmetry.Cube.Item

/-! Both ends of a socket may be turned together. The local part
keeps its price and each remote part stays admissible. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Symmetry.Cube

open Network Network.Flow Slot
open Recovery.Letter.Restart.Symmetry (Group3 point_linear)
open Mark.Orbit (polarity sign_mul)
open scoped Classical

variable {κ : Type} {F : Frame κ} {u : ℝ} (g h : Group3)

def family (w : Family) : Family := ⟨w.1,item g ∘ w.2⟩

theorem nodes (w : Family) :
    Mark.Tree.nodes (family g w) = (Mark.Tree.nodes w).image (item g) := by
  rw [Mark.Tree.nodes,Mark.Tree.nodes,Finset.image_image]
  rfl

theorem legal {w : Family} {A B : ℝ} (hw : Legal A B w.2) :
    Legal A B (family g w).2 := fun _ _ h => (free g _ _ _ _).mpr (hw h)

theorem tuned {w : Family} (hw : F.Tuned w) : F.Tuned (family g w) := by
  intro i
  change F.period ^ F.octave (item g (w.2 i)).first = (item g (w.2 i)).first
  rw [first]
  exact hw i

theorem valid {w : Family} (hw : ValidLocal F u w) : ValidLocal F u (family g w) := by
  refine ⟨legal g hw.1,tuned g hw.2.1,fun i => ?_⟩
  change ‖(item g (w.2 i)).center‖ + F.protect * (item g (w.2 i)).last F.ratio.val < u
  rw [center_item,last,LinearIsometryEquiv.norm_map]
  exact hw.2.2 i

theorem remote {w : Family} (hw : Mark.Book.Remote F w) : Mark.Book.Remote F (family g w) :=
  ⟨legal g hw.legal,tuned g hw.tuned,fun i => (clear g _ _ _).mpr (hw.clear i)⟩

def turn (w : Local F u) : Local F u := ⟨family g w.val,valid g w.property⟩

theorem turn_mul (w : Local F u) : turn g (turn h w) = turn (g*h) w :=
  Subtype.ext (Sigma.ext rfl (heq_of_eq (funext fun i => item_mul g h (w.val.2 i))))

theorem turn_one (w : Local F u) : turn 1 w = w :=
  Subtype.ext (Sigma.ext rfl (heq_of_eq (funext fun i => item_one (w.val.2 i))))

theorem price_turn (η : ℝ) (w : Local F u) :
    Slot.price F η (turn g w).val = Slot.price F η w.val := by
  simp only [Slot.price,Slot.size,count,gaps,turn,family,Function.comp_apply,marks,center_item,first]
  rw [omega_turn g.1 (fun i => (w.val.2 i).center)]
  rfl

theorem polarity_mul (w : Family) :
    polarity (g*h).2 w = polarity h.2 w * polarity g.2 (family h w) := by
  unfold polarity family
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  simp only [Function.comp_apply]
  cases w.2 i with
  | inl z => exact sign_mul g.2 h.2 z.2.2
  | inr z => exact (one_mul _).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Symmetry.Cube
end
