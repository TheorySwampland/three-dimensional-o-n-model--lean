module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Orbit.Internal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Draw.Carry

/-! Internal equivariance of the actual centered coordinates is valid even
off the physical subspace. It propagates through all priced packets. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Orbit.Sign

open Finset Atlas Pressure.Geometry
open Spherical.Projection
open Spherical.Projection.Carrier
open scoped Classical
open Network.Flow
open Spherical.Projection.Registration (Model)
open Letter.Period.Magnetic (N)
open Mixed (Graph)
open Cost (Stage)

variable {n b : ℕ} {A : ℝ} {ha : 0 ≤ A}
    {κ E U : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup U] [NormedSpace ℝ U] {F : Frame κ} {M : Model F}
    {c D B p δ R Z H L C : ℝ} {k : ℕ}

set_option maxHeartbeats 530000
set_option synthInstance.maxHeartbeats 120000

local notation "W₀" => Carrier.Common E
local notation "σ" => (1/((n*b:ℕ):ℝ))
local notation "ρ" => (1/(n:ℝ))
open Reference Translation.Vacuum
variable {f : Carrier.Common E ≃ₗᵢ[ℝ] Carrier.Common E}
    {s : Step M E U n b ha k c D B p δ R Z H L C}
attribute [local irreducible] Geometry.source Cost.Stage.dispatch
private theorem display {I J : Type} {b' : ℝ} (d : Cost.Display M E U I k b' p D)
    (hf : Total f) (hp : ∀ j, Packet f d.S (d.P j))
    (site : J → Finset I) (t : Finset J) (hn : t.Nonempty)
    (x y : ↥t → W₀) (he : ∀ j, f (x j) = y j) :
    f (d.costed site t hn x) = d.costed site t hn y := by
  unfold Cost.Display.costed
  rw [map_smul,gather f d.S (d.P _) hf (hp _) M d.z d.scale t site hn x,funext he]

structure Parity (s : Step M E U n b ha k c D B p δ R Z H L C)
    (f : Carrier.Common E ≃ₗᵢ[ℝ] Carrier.Common E) : Prop where
  inlet : s.x.sign = action (n*b) ha f
  outlet : s.y.sign = action n ha f
  stage : Commutes s.w f
  empty : f s.m.empty = s.m.empty
  read : ∀ i z, s.m.read i (f z) = s.m.read i z

namespace Parity

variable (h : Parity s f)
include h

theorem value (v : Body (n*b) ha (W₀)) (i : Finset (Cell (n*b))) :
    scale b p k i.card (s.m.read i) ((s.x.axis s.m s.he).pick i (s.x.sign v)) =
      scale b p k i.card (s.m.read i) ((s.x.axis s.m s.he).pick i v) := by
  change scale b p k i.card (s.m.read i) (Record.coordinate i (s.x.sign v)) =
    scale b p k i.card (s.m.read i) (Record.coordinate i v)
  rw [h.inlet,Sign.apply,scale,_root_.smul_apply,_root_.smul_apply,h.read]

theorem image (v : Body (n*b) ha (W₀)) (j : Object (Cell (n*b))) :
    f ((s.x.axis s.m s.he).image v j) = (s.x.axis s.m s.he).image (s.x.sign v) j := by
  cases j with
  | inl i =>
    change f (Terms.centered s.m i (Record.coordinate i v)) =
      Terms.centered s.m i (Record.coordinate i (s.x.sign v))
    rw [h.inlet,Sign.apply,Terms.centered,scale,_root_.smul_apply,_root_.smul_apply,
      _root_.sub_apply,_root_.sub_apply,ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.smulRight_apply,s.take,one_apply_eq_self,one_apply_eq_self,
      h.read,map_smul,map_sub,map_smul,h.empty]
  | inr t =>
    let q := s.x.axis s.m s.he
    let fee := fun y (i : Finset (Cell (n*b))) => scale b p k i.card (s.m.read i) (q.pick i y)
    change f (Cost.adjustment s.x.layer.G (fee v) t • s.m.empty) =
      Cost.adjustment s.x.layer.G (fee (s.x.sign v)) t • s.m.empty
    rw [map_smul,h.empty,show fee (s.x.sign v) = fee v from funext (h.value v)]

theorem assigned (v : Body (n*b) ha (W₀)) {j : Cluster (n*b)}
    (hj : j ∈ Draw.domain n b ha) :
    f (s.q.assigned s.x s.y s.a s.m s.he v j) =
      s.q.assigned s.x s.y s.a s.m s.he (s.x.sign v) j := by
  by_cases hd : admitted s.x.layer.G s.x.layer.S (Draw.payload j)
  · rw [s.q.assigned_live s.x s.y s.a s.m s.he v j hd,
      s.q.assigned_live s.x s.y s.a s.m s.he (s.x.sign v) j hd,map_smul,
      Terms.direct,dite_eq_left (Draw.member.mp hj),Terms.direct,dite_eq_left (Draw.member.mp hj),
      dispatch (h.stage.branch s.a (Draw.side j))]
    simp only [h.image]
  rw [s.q.assigned_dead s.x s.y s.a s.m s.he v j hd,
    s.q.assigned_dead s.x s.y s.a s.m s.he (s.x.sign v) j hd,map_zero]

theorem costed (v : Body (n*b) ha (W₀)) (t : Finset (Cluster (n*b))) (hn : t.Nonempty)
    (hs : t ⊆ Draw.domain n b ha) :
    f (s.q.packetAt s.x s.y s.a s.m s.he v t hn) =
      s.q.packetAt s.x s.y s.a s.m s.he (s.x.sign v) t hn := by
  exact display s.q.display h.stage.total h.stage.packet (Draw.site s.a s.w.positive) t hn
    (fun j => s.q.assigned s.x s.y s.a s.m s.he v j.val)
    (fun j => s.q.assigned s.x s.y s.a s.m s.he (s.x.sign v) j.val)
    (fun j => h.assigned v (hs j.property))

variable [CompleteSpace E]

theorem product (v : Body (n*b) ha (W₀)) (hv : ‖v‖ ≤ R+R)
    (t : Finset (Cluster (n*b))) (hn : t.Nonempty) (hs : t ⊆ Draw.domain n b ha) :
    s.y.sign (s.combine.product t v) = s.combine.product t (s.x.sign v) := by
  have hx : ‖s.x.sign v‖ ≤ R+R := by rw [h.inlet]; exact (contract f v).trans hv
  refine (congrArg s.y.sign (s.q.product_read s.x s.y s.a s.m s.he hv hn hs)).trans
    (Eq.trans ?_ (s.q.product_read s.x s.y s.a s.m s.he hx hn hs).symm)
  rw [h.outlet,Sign.insert,h.costed v t hn hs]

theorem symmetric : s.combine.Symmetric := by
  refine ⟨s.q.paired_zero s.x s.y s.a s.m s.he,?_⟩
  intro t ht v hv
  exact h.product v hv t (s.combine.nonempty ht).2 (s.combine.nonempty ht).1

end Parity

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Orbit.Sign
end
