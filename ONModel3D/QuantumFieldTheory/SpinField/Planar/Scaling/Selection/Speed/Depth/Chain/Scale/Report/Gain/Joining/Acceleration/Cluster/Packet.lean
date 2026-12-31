module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Cluster.Size
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Bundle.Arc
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Bundle.Read
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Register.Layout
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Register.Order
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Register.Fiber

/-! On an isolated singleton use only the lifted input.
All other activated supports retain their original chart.
The choice depends solely on the registered packet. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Cluster

open Filter
open scoped Topology


open scoped Classical
open Finset
variable {s d y : ℕ} {q C L ε : ℝ}

open Network Network.Flow
open Network.Flow.Slot (Mass Local scale)
open Letter.Period.Magnetic (N)
open Support (Space Fiber)
open Acceleration.Bundle (Pair Activity)
open Register (Packet Geometry Isolated anchor output size width_real)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
variable {κ : Type} {F : Frame κ} {u r H δ : ℝ} {η : Wide}
    {a m : ℕ} {X Y : Finset Site} {D : Finset (Finset Site)}

structure Scheme (F : Frame κ) (u r H δ : ℝ) (m a : ℕ) : Prop where
  geometry : Geometry m H r u δ
  period : ∃ p : ℤ, (width m:ℝ)⁻¹ = F.period^p
  narrow : (scale F a).val*u ≤ r*δ/10
  protect : 1 ≤ F.protect
  small : u < 1/2
  room : r*(1/2+δ) ≤ u

def castMap {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (e : X = Y) (T : G →L[ℝ] Space F u r X) : G →L[ℝ] Space F u r Y := e ▸ T

theorem cast_norm {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (e : X = Y) (T : G →L[ℝ] Space F u r X) (z : G) :
    ‖castMap e T z‖ = ‖T z‖ := by subst Y; rfl

theorem cast_same {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (e : X = Y) (T : G →L[ℝ] Space F u r X) {x z : G} (h : T x = T z) :
    castMap e T x = castMap e T z := by subst Y; exact h

def entry (F : Frame κ) (u r q : ℝ) (m : ℕ) (H : ℝ)
    (D : Finset (Finset Site)) (X : Finset Site) :
    Pair F u r →L[ℝ] Space F u r (Register.source m H D X) :=
  if h : Isolated m H D X then
    castMap (show {0} = Register.source m H D X by rw [Register.source,ite_eq_left h])
      ((Support.toSingle r).comp ((Bundle.get (fun _ => Mass F u) (anchor X)).comp
        (ContinuousLinearMap.snd ℝ _ _)))
  else
    castMap (show X = Register.source m H D X by rw [Register.source,ite_eq_right h])
      ((Bundle.view F u r (q^2) X).comp (ContinuousLinearMap.fst ℝ _ _))

theorem entry_bound (hq : 1 ≤ q) :
    ‖entry F u r q m H D X‖ ≤ (Bundle.weight (q^2) X)⁻¹ := by
  have hp := one_pos.trans_le hq
  refine ContinuousLinearMap.opNorm_le_bound _ (inv_pos.mpr
    (Bundle.weight_pos (sq_pos_of_pos hp) X)).le fun z => ?_
  by_cases hh : Isolated m H D X
  · have he : Bundle.weight (q^2) X = 1 := by rw [Bundle.weight,hh.1,Nat.sub_self,pow_zero]
    rw [he,inv_one,one_mul]
    rw [entry,dite_eq_left hh,cast_norm]
    exact (N.reindex_bound _ _ _).trans
      ((lp.norm_apply_le_norm ENNReal.top_ne_zero z.2 (anchor X)).trans (norm_snd_le z))
  rw [entry,dite_eq_right hh,cast_norm]
  exact (Bundle.view F u r (q^2) X).le_of_opNorm_le_of_le
    (Bundle.view_norm (sq_pos_of_pos hp) X) (norm_fst_le z)

variable (g : Scheme F u r H δ m a) (h : Packet H D)

def site (i : Fin D.card) := (h.enumerate i).val

def layout : Support.Layout F u (r*(1/2+δ)) r r
    (fun i => Register.source m H D (site h i)) (output m D) :=
  Register.layout g.geometry h g.period g.narrow (site h)
    (Subtype.val_injective.comp h.enumerate.injective) (fun i => (h.enumerate i).property)


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Cluster
end
