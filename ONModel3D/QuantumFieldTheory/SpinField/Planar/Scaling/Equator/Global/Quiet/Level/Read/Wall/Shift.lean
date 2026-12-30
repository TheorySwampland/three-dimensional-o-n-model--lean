module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Prior.Sheet.Screen
import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.Packing

/-! The interior bond weight and the conditional Haar integral
commute with translation. The outer volume enters only through
containment of the neighbours of the chosen interior. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Read.Wall

open MeasureTheory Finset StatisticalMechanics
open Prior.Volume Prior.Sheet
open NonGaussian (betaChi)
open scoped InnerProductSpace

variable {c : Site} {S V : Finset Site} {m n : ℕ}

theorem move_back (c : Site) (S : Finset Site) : move c (move (-c) S) = S := by
  ext x
  obtain ⟨z,rfl⟩ := (Equiv.addLeft c).surjective x
  change c + z ∈ move c _ ↔ c + z ∈ S
  rw [mem_move]
  have h := mem_move (Λ := S) (-c) (c+z)
  rwa [neg_add_cancel_left] at h

theorem shift_back (c : Site) (x : Config) : shift (-c) (shift c x) = x := by
  funext i
  simp [shift]

theorem move_union (c : Site) (S V : Finset Site) : move c (S ∪ V) = move c S ∪ move c V :=
  Finset.map_union _ _

theorem move_neighbors (c : Site) (V : Finset Site) :
    neighborhood (move c V) ⊆ move c (neighborhood V) :=
  PhaseDiagram.XY.Current.Packing.neighborhood_move_subset c V

theorem shifts (c : Site) : MeasurePreserving (shift c) haar haar := by
  refine ⟨(continuous_shift c).measurable,Measure.eq_infinitePi _ fun s t ht => ?_⟩
  let u (i : Site) := t (-c+i)
  have he : shift (N := 2) c ⁻¹' (s : Set Site).pi t =
      ((move c s) : Set Site).pi u := by
    ext x
    simp only [Set.mem_preimage,Set.mem_pi,mem_coe]
    constructor
    · intro h i hi
      obtain ⟨j,hj,rfl⟩ := mem_map.mp hi
      change x (c+j) ∈ t (-c+(c+j))
      rw [neg_add_cancel_left]
      exact h j hj
    · intro h i hi
      have hm := h (c+i) ((mem_move ..).mpr hi)
      simpa only [u,shift,neg_add_cancel_left] using hm
  rw [Measure.map_apply (continuous_shift c).measurable
    (MeasurableSet.pi s.countable_toSet fun i _ => ht i),he,haar,
    Measure.infinitePi_pi _ (fun i _ => ht (-c+i)),move,prod_map]
  exact prod_congr rfl fun i _ => by
    change sphereLaw 2 (t (-c+(c+i))) = _
    rw [neg_add_cancel_left]

theorem mean_shift (c : Site) (S : Finset Site) {f : Config → ℝ}
    (hf : Continuous f) (x : Config) :
    mean (move c S) (fun z => f (shift c z)) x = mean S f (shift c x) := by
  have he (y : Config) : shift c (blend (move c S) x y) = blend S (shift c x) (shift c y) := by
    funext i
    simp only [shift,blend,mem_move]
  have hc : Continuous (fun z => f (blend S (shift c x) z)) :=
    hf.comp ((continuous_blend S).comp (Continuous.prodMk_right _))
  have hi := integral_map (μ := haar) (continuous_shift c).measurable.aemeasurable
    hc.aestronglyMeasurable
  rw [(shifts c).map_eq] at hi
  simp only [mean,he]
  exact hi.symm

private theorem spin_value {i : Site} (h : i ∈ box n) (x : Config) :
    spin n i x = (x i).val := by
  rw [spin,field,dite_eq_left h]
  rfl

private theorem interior (hv : neighborhood V ⊆ box n) (x : Config) :
    Prior.Sheet.inner n V x = Real.exp (betaChi * ∑ e ∈ incidentBonds V,
      ⟪(x e.1).val,(x (target e)).val⟫_ℝ) := by
  have hV := (subset_neighborhood _).trans hv
  have he : (incidentBonds (box n)).filter (· ∈ incidentBonds V) = incidentBonds V := by
    ext e
    refine ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨?_,h⟩⟩
    exact mem_incident.mpr ((mem_incident.mp h).imp (fun h => hV h) (fun h => hV h))
  rw [Prior.Sheet.inner,he]
  refine congrArg (fun t => Real.exp (betaChi*t)) (sum_congr rfl fun e h => ?_)
  rw [bond,spin_value (hv (endpoints_mem h).1),spin_value (hv (endpoints_mem h).2)]

theorem interior_shift (hv : neighborhood V ⊆ box m)
    (hv' : neighborhood (move c V) ⊆ box n) (x : Config) :
    Prior.Sheet.inner n (move c V) x = Prior.Sheet.inner m V (shift c x) := by
  rw [interior hv',interior hv,← sum_move_incident c V]
  simp only [shift,target,add_assoc]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Read.Wall
end
