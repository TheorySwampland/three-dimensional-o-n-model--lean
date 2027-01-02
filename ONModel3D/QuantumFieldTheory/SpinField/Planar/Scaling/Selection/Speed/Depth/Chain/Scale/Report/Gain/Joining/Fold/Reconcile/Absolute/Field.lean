module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Reconcile.Absolute.Index
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Reconcile.Absolute.Site
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Restore.Terminal.Nesting
import Mathlib.Tactic.Linarith

/-! Each unshifted sensor is supported on the same absolute field. Its location is covered even when the reference chart uses a different depth. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Absolute

open Critical Network Finset
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open Flow.Mark (Leg Book)
open Magnetic.Word.Geometry (Ready scene Allowed)
open QFTInfra.Foundation (Point radius)
open Contact (marks Words)
open Survey (Index)
open scoped Classical

variable {κ : Type} {F : Flow.Frame κ} {b : Book κ} {d r ρ : Spacing}
    {t : F.Tone} {u : Words t} {ε : ℝ} {m j k n : ℕ}

open TreeJet.Layout (diameter outer)
open Relay.Layout (level)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Reference
variable [Fintype κ] {A : Type} [Fintype A]
    {N B l : ℕ} {R : Spacing} {K : Channel (width m) A}
    {h : Relay.Layout.Context K N j B n 0 R ρ F b ε r}
    {x : Index (list b t l u) → Location.Index b n}

theorem placed (h : Relay.Layout.Context K N j B n 0 R ρ F b ε r) (y : Location.Index b n) :
    Relay.Layout.Placed m N j (diameter ρ (actual F r y)) (actual F r y).1 :=
  (h.plan.zone y.index y.valid).foot y.bound

theorem Realizes.domain (hx : Realizes b r t l u x)
    (h : Relay.Layout.Context K N j B n 0 R ρ F b ε r) (i) :
    ((list b t l u).get i).1 ∈ Relay.Layout.domain m j := by
  rw [hx.site i]
  exact Relay.Restore.Terminal.point_mem (placed h (x i))

theorem Realizes.separate (hx : Realizes b r t l u x)
    (h : Relay.Layout.Context K N j B n 0 R ρ F b ε r) (hu : Ready ε t l u) :
    Pairwise fun i k => Disjoint
      (outer m (j^N) (diameter ρ (actual F r (x i))) (actual F r (x i)).1 : Set Site)
      (outer m (j^N) (diameter ρ (actual F r (x k))) (actual F r (x k)).1 : Set Site) := by
  have ht (i : Index (list b t l u)) : TreeJet.Layout.Room m (j^N)
      (diameter ρ ((list b t l u).get i)) := by
    rw [hx.site i]
    exact (placed h (x i)).room
  have hh := apart hu h.plan.start.short
    ((mul_le_mul_of_nonneg_right (by norm_num : (2:ℝ) ≤ 64) ρ.property.le).trans h.spread) ht
  intro i k hik
  have he := hh hik
  dsimp only at he
  rw [hx.site i,hx.site k] at he
  exact he

theorem Realizes.bound (hx : Realizes b r t l u x)
    (h : Relay.Layout.Context K N j B n 0 R ρ F b ε r)
    (hv : ∀ i ≤ n, (B:ℝ)^i*r.val ≤ (width m:ℝ)^j) (hj : j ≤ 2*l) (i) :
    ‖((list b t l u).get i).1‖ ≤ 12*(width m:ℝ)^(2*l+1) := by
  let y := x i
  let v := Relay.Layout.level F.ratio r y.index
  rw [hx.site i]
  change ‖Relay.Layout.point 0 v y.point‖ ≤ _
  have hp := Relay.Layout.point_upper 0 v y.point
  rw [sub_zero] at hp
  have ht : v.val ≤ (width m:ℝ)^j := by
    change F.ratio.val^y.index*r.val ≤ _
    rw [h.plan.ratio]
    exact hv y.index y.valid
  have hn := (Collision.norm_le_radius _).trans y.bound
  have hb : (1:ℝ) ≤ width m := Nat.one_le_cast.mpr (width_pos m)
  have ha : 1 ≤ (width m:ℝ)^j := one_le_pow₀ hb
  have hu := pow_le_pow_right₀ hb (show j ≤ 2*l+1 by omega)
  linarith only [hp,ht,ha,hu,mul_le_mul_of_nonneg_left hn v.property.le]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Absolute
end
