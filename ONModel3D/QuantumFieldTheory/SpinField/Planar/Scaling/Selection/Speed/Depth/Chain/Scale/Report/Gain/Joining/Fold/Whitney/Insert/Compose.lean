module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Whitney.Insert.Expand
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Whitney.Insert.Ray
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Recenter.Lipschitz

/-! Transport a single measured insertion through the two actual arguments. The error from truncating each composition is uniform on its original ball. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Whitney.Insert

set_option maxHeartbeats 1300000

open Filter Asymptotics Finset Meet
open Lag.Recenter (radius room room_positive pay_room positive included weighted
  weighted_bound weighted_jet scaled_cut pay_radius)
open Meet.Green (Controlled)
open Selection.Path
open Selection.Path.Series (Family)
open Selection.Path.Move (Agree Translates)
open Actual.Update.Power (weightCost)
open scoped Topology

variable {σ : Type*} {f : Filter σ} {a b : σ → ℝ}
    {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {P Q : Family σ X ℝ} {d : σ → X}

variable {R T : Family σ X X} {x y : σ → X}

theorem retain (ha : PositiveScale f a)
    (hp : Controlled f (radius a) P) (hr : Controlled f (radius a) R)
    (h₀ : ∀ u, R u 0 = 0) (hx : x =O[f] a) :
    Agree f a (fun m => jet P m (jet R m x))
      (value fun u => Profile.ray ((P u).comp (R u)) (x u)) := by
  intro N
  filter_upwards [eventually_ge_atTop (2*N)] with m hm
  have he := ray_value (fun u => (P u).comp (R u)) x m
  rw [he]
  exact (hr.compose hp (positive ha) (included ha hx) h₀ m).trans (pay_radius ha N m hm)

theorem adjusted (ha : PositiveScale f a) (hp : Controlled f (radius a) P)
    {z z' : ℕ → σ → X} (hz : ∀ m, z m =O[f] room a) (hz' : ∀ m, z' m =O[f] room a)
    (h : Agree f a z z') :
    Agree f a (fun m => jet P m (z m)) (fun m => jet P m (z' m)) := by
  intro N
  filter_upwards [h (N+1),eventually_ge_atTop 1] with m hm hk
  apply scaled_cut ha
  refine ((Lag.Recenter.jet_lipschitz ha (weighted_bound ha hp)
    (hz m) (hz' m) hk).trans hm).congr_left fun u => ?_
  rw [weighted_jet,weighted_jet,smul_sub]

theorem Small.composed (h : Small f b d P Q) (ha : PositiveScale f a)
    (hb : PositiveScale f b) (hba : b =O[f] room a) (hd : d =O[f] b)
    (hp : Controlled f (radius a) P) (hq : Controlled f (radius a) Q)
    (hr : Controlled f (radius a) R) (ht : Controlled f (radius a) T)
    (hr₀ : ∀ u, R u 0 = 0) (ht₀ : ∀ u, T u 0 = 0)
    (hx : x =O[f] a) (hy : y =O[f] a)
    (hm : Agree f a (fun m => jet R m x) (fun m => d+jet T m y)) :
    Compared f a (fun u => Profile.ray ((P u).comp (R u)) (x u))
      (fun u => Profile.ray ((Q u).comp (T u)) (y u)) := by
  have hv (m : ℕ) : jet T m y =O[f] room a :=
    ht.small (positive ha) (included ha hy) ht₀ m
  have hu (m : ℕ) : jet R m x =O[f] room a :=
    hr.small (positive ha) (included ha hx) hr₀ m
  have he := adjusted ha hp hu (fun m => (hd.trans hba).add (hv m)) hm
  refine ⟨⟨1,ray_cost ha hx (hr.comp hp (positive ha))⟩,
    ⟨1,ray_cost ha hy (ht.comp hq (positive ha))⟩,?_⟩
  exact (retain ha hp hr hr₀ hx).symm.trans
    (he.trans ((h.evaluate ha hb hba hd hp hq hv).symm.trans (retain ha hq ht ht₀ hy)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Whitney.Insert
end
