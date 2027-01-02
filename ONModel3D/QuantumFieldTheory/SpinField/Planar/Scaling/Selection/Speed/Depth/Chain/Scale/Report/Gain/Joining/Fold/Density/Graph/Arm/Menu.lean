module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Arm.Reader
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Arm.Label
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Reconcile.Endpoint.Panel

/-! Both endpoint templates are measured under the same substitution.
The true center is restored before taking products over the letters. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Limb

open Network Network.Flow Network.Flow.Mark Finset PowerSeries
open WordJet (Direction)
open Critical (Spacing)
open QFTInfra.Foundation (Point)
open Reconcile
open scoped Classical

variable {κ Ω : Type} [Fintype κ] {b : Book κ} {F : Frame κ} {z : Point 2}
    {d r : Spacing} {n i : ℕ} {U : ℕ → Point 2 → Fin 2 → Ω → Direction}
    {V : Leg → Ω → Direction}

def stage (F : Frame κ) (z : Point 2) (d r : Spacing) (i : ℕ) : Sphere :=
  (z,d * Relay.Layout.level F.ratio r i)

variable (h : Matching F b z d r n U V)

include h

theorem Matching.pattern (hi : i ≤ n) {p : Flow.Pattern} (hp : Endpoint.Registered b p) :
    place V (word Direction (p.at b.unit (stage F z d r i))) = Endpoint.read (U i) p := by
  rw [place_word,Endpoint.read]
  refine prod_congr rfl fun j _ => ?_
  have hu := h ⟨i,hi,p.point j,(hp j).1,(hp j).2,p.color j⟩
  simp only [shift,Location.label,Location.sphere,zero_add] at hu
  exact hu

theorem Matching.front (he : F.ends = b.ends) (hi : i ≤ n) (a : κ) :
    place V (b.front Direction (stage F z d r i) a) = Endpoint.front F.ends (U i) a := by
  have hx : b.front Direction (stage F z d r i) a =
      ∑ k, C (F.ends.right a k) •
        word Direction ((F.ends.inner k).at b.unit (stage F z d r i)) := by
    rw [he,b.front_eq]
    rfl
  rw [hx,Endpoint.front,map_sum]
  exact sum_congr rfl fun k _ => by rw [map_smul,h.pattern hi (Endpoint.inner_registered he k)]

theorem Matching.rear (he : F.ends = b.ends) (hi : i ≤ n) (a : κ) :
    place V (b.rear Direction (stage F z d r i) a) = Endpoint.rear F.ends (U i) a := by
  have hx : b.rear Direction (stage F z d r i) a =
      ∑ k, C (F.ends.left a k) •
        word Direction ((F.ends.outer k).at b.unit (stage F z d r i)) := by
    rw [he,b.rear_eq]
    rfl
  rw [hx,Endpoint.rear,map_sum]
  exact sum_congr rfl fun k _ => by rw [map_smul,h.pattern hi (Endpoint.outer_registered he k)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Limb
end
