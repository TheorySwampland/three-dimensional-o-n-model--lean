module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Local.Contact.Transport


/-! The inward operator composes at the level of graph jets. In particular each weighted step fixes the readings of the original centered magnetic leg. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Local.Contact

open Network Network.Flow MeasureTheory Set Filter
open Flow.Slot (Mass point scale Room)
open Placement (Layout)
open Critical (Spacing)
open UniqueCFT.Rigidity.Arc (Jet)
open QFTInfra.Foundation (Point radius)
open Current.Multiple (norm_le_radius radius_le_norm)
open scoped Topology Classical

variable {κ : Type} {F : Network.Flow.Frame κ} {q u v γ : ℝ} {η : Wide} {k : ℕ}
    {S : Set (Point 2)}


open Module
open Selection.Return.Local.Response
open Power (shift)
open Word (Rule Data Charged Recognizes attach leg)
open Mark.Book (Remote)
attribute [local instance] jetGroup jetSpace jetComplete


open Link.Sheet (layer)
open Initial.Window (reduced shrink)
open Placement (place)
open Mark (undo)

variable {n : ℕ} {P : Family → Jet ℂ n} {H : Family → Jet ℂ (n+1)} {D : Data n}
    {P₁ : Probes n F u}
    (h : Room F u η γ) (p' : Full.Chart η P₁ P) (r : Rule F P H D)
    {O : Family} (ho : Exterior F u O)


theorem evaluate_layer (d : Jet ℂ n) (k : ℕ) (Y : Values n (Mass F u)) (T : Mass F u →L[ℝ] ℝ) :
    evaluate (layer h d k Y) T = d^k * evaluate Y (T.comp (shrink h k)) := by
  rw [layer,Radial.graded,ContinuousLinearMap.comp_apply,Power.evaluate_pow]
  rfl

theorem layer_add (d : Jet ℂ n) (i j : ℕ) (Y : Values n (Mass F u)) :
    layer h d i (layer h d j Y) = layer h d (i+j) Y := by
  refine expand_ext fun T => ?_
  rw [evaluate_layer,evaluate_layer,evaluate_layer,pow_add d i j,mul_assoc]
  have he : (T.comp (shrink h i)).comp (shrink h j) = T.comp (shrink h (i+j)) := by
    ext x
    rw [ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.comp_apply,shrink_twice]
  rw [he]

variable (b : Flow.Slot.Placement F u) (i : Fin 2)

theorem leg_reduced (k : ℕ) :
    (reduced h k (h.centerLeg b i)).val = leg F k i := by
  refine Sigma.ext rfl (heq_of_eq (funext fun j => ?_))
  change (Sum.inl ((scale F k).val • (0 : Point 2),scale F k * F.ends.unit,i) : Item) = _
  rw [smul_zero]
  rfl

include h b ho in
theorem leg_valid (k : ℕ) : Initial.Place.Valid F (Flow.join O (leg F k i)) := by
  rw [← leg_reduced h b i]
  exact ho.join h.fit.one _

include ho p' in
theorem leg_read {d : Jet ℂ n} (hd : Charged F P D d) (hp : Plain O)
    (z : Jet ℂ n) (k : ℕ) :
    pair (P₁ O) (layer h d k (Power.pure z (point η (h.centerLeg b i)))) =
      P (attach O i F.ends.unit) * z := by
  have hv : Initial.Place.Valid F (attach O i F.ends.unit) :=
    ho.join h.fit.one (h.centerLeg b i)
  rw [layer,Radial.graded_pure,Initial.Window.shrink_point,pair_pure]
  change Full.testAt (P₁ O) (point η _) * _ = _
  rw [p'.point_eq,leg_reduced,← mul_assoc,mul_comm _ (d^k),hd.value O i k hp hv
    (leg_valid h ho b i k)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Local.Contact
end
