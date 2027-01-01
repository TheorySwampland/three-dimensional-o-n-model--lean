module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Bow.Contact.Target
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Bow.Shoulder.Opposite
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Bow.Shoulder.Short
import Mathlib.Tactic.Ring

/-! Assemble all seven local contact comparisons for one
angular scale. At a half turn the two far endpoints carry the
same types of tangent shoulders as the near ones. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Bow.Contact

open Real Set
open Bow.Fan (convexChart concaveChart)
open Bow.Shoulder (parts)

variable {θ d u β w l : ℝ}

theorem Panel.upper_parts (h : Panel θ d u β w l) (b : ℝ) :
    Parts θ w l (convexChart θ d b u)
      (fun r => upper (θ,r) d b (b+u)) (fun r => upper (θ,r) d (b-u) b) := by
  refine parts (fun _ => h.upper_rim b) (Shoulder.near_outer h b) ?_
  rcases h.sector with hu|rfl
  · exact Shoulder.far_outer h hu b
  exact Shoulder.opposite_outer h b

theorem Panel.lower_parts (h : Panel θ d u β w l) (b : ℝ) :
    Parts θ w l (concaveChart θ d b u)
      (fun r => lower (θ,r) d b (b+u)) (fun r => lower (θ,r) d (b-u) b) := by
  refine parts (fun _ => h.lower_rim b) ?_ (Shoulder.near_inner h b)
  rcases h.sector with hu|rfl
  · exact Shoulder.far_inner h hu b
  exact Shoulder.opposite_inner h b

theorem target : Target := by
  intro θ d u β w l b h
  have ha : Panel θ d (2*(u/2)) β w l := by rwa [show 2*(u/2) = u by ring]
  have hb := Shoulder.short_plus ha b
  have hc := Shoulder.short_minus ha b
  rw [show 2*(u/2) = u by ring] at hb hc
  exact ⟨h.upper_parts b,h.lower_parts b,Shoulder.joined h b,Shoulder.met h b,
    fun hu => Shoulder.pair h hu b,hb,hc⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Bow.Contact
end
