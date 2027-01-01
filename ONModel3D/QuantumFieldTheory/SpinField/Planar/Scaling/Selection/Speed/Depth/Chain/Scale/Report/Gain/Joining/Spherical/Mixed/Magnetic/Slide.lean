module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Magnetic.Agreement
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Move

/-! Displace precisely the letters at the exceptional point. A
common displacement preserves coincident locations. The resulting
algebra map fixes every word already in the chart domain. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Magnetic.Slide

open Finset Network Network.Flow Network.Flow.Mark
open QFTInfra.Foundation (Point)
open Speed.Depth.Radial.Magnetic.Word
open scoped Classical

variable (z w : Atlas.Space) (t : Point 2)

def point (x : Point 2) := if x ∈ Atlas.openDomain z w then x else x+t

theorem avoids (ht : t ≠ 0) (x : Point 2) : point z w t x ∈ Atlas.openDomain z w := by
  unfold point
  split
  · assumption
  next hx =>
    intro h
    exact ht (add_eq_left.mp (Atlas.chart_inj z (h.trans (not_ne_iff.mp hx).symm)))

def moved (v : Family) : Family :=
  ⟨v.1,fun i => .inl (point z w t (v.2 i).center,(v.2 i).pin.2)⟩

def act : Space ℝ →ₐ[ℝ] Space ℝ :=
  substitute (fun x : Leg => token ℝ (point z w t x.1,x.2))

theorem token_act (x : Leg) :
    act z w t (token ℝ x) = token ℝ (point z w t x.1,x.2) := by
  rw [token,Cut.Free.token,act,substitute_single,one_smul,Multiset.map_singleton,
    Multiset.prod_singleton]

theorem word_act (v : Family) :
    act z w t (word ℝ v) = word ℝ (moved z w t v) := by
  rw [word,word,map_prod]
  refine prod_congr rfl fun i _ => ?_
  rw [token_act]
  change token ℝ (point z w t (v.2 i).pin.1,(v.2 i).pin.2) =
    token ℝ (point z w t (v.2 i).center,(v.2 i).pin.2)
  cases v.2 i <;> rfl

theorem supported (ht : t ≠ 0) (x : Space ℝ) : act z w t x ∈ allowed ℝ z w := by
  induction x using word_induction with
  | h v _ =>
    rw [word_act]
    exact Valid.word (v := moved z w t v) (fun _ => avoids z w t ht _)
  | ha a b ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
  | hs r y hy => rw [map_smul]; exact Submodule.smul_mem _ r hy

theorem fixed {x : Space ℝ} (hx : x ∈ allowed ℝ z w) : act z w t x = x := by
  refine Submodule.span_induction (p := fun y _ => act z w t y = y) ?_ (map_zero _)
    (fun _ _ _ _ ha hb => by rw [map_add,ha,hb])
    (fun _ _ _ hy => by rw [map_smul,hy]) hx
  rintro _ ⟨v,hv,rfl⟩
  rw [word_act,word,word]
  refine prod_congr rfl fun i _ => ?_
  change token ℝ (point z w t (v.2 i).center,(v.2 i).pin.2) = _
  rw [point,ite_eq_left (hv i)]
  cases v.2 i <;> rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Magnetic.Slide
end
