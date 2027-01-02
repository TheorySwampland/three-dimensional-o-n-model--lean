module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Reconcile.Absolute.Point
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Layout.Site
import Mathlib.Tactic.Linarith

/-! Use the chart separation of ready words on the unshifted lattice. The reporting exponent is independent of the depth at which the chart was normalized. -/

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

open TreeJet.Layout (diameter outer Room)
open Stress (position)
open Magnetic.Word.Geometry (loc unit)

theorem close {v : Network.Flow.Mark.Leg} (h : Room m k (diameter ρ (point d v)))
    {x : Site} (hx : x ∈ outer m k (diameter ρ (point d v)) (point d v).1) :
    dist (position d x) v.1 ≤ ρ.val * v.2.1.val := by
  have hi : d.val * diameter ρ (point d v) ≤ ρ.val * v.2.1.val := by
    refine (mul_le_mul_of_nonneg_left (TreeJet.Layout.diameter_le ..) d.property.le).trans ?_
    rw [mul_left_comm]
    refine mul_le_mul_of_nonneg_left ?_ ρ.property.le
    rw [mul_comm,← le_div_iff₀ d.property]
    exact Nat.floor_le (div_pos v.2.1.property d.property).le
  refine (dist_triangle _ (position d (point d v).1) _).trans ?_
  rw [TreeJet.Layout.position_dist]
  have he := mul_le_mul_of_nonneg_left (h.limit hx) d.property.le
  have hn : (2:ℝ) ≤ diameter ρ (point d v) := by
    exact_mod_cast (show 2 ≤ diameter ρ (point d v) from (by decide : 2 ≤ 64).trans h.minimum)
  refine (add_le_add he (Collision.rounded_dist d v.1)).trans (le_trans ?_ hi)
  rw [← mul_div_assoc]
  linarith only [mul_le_mul_of_nonneg_left hn d.property.le]

theorem located {i : Index (list b t j u)}
    (h : Room m k (diameter ρ ((list b t j u).get i))) (hb : b.unit.val ≤ 1)
    {x : Site} (hx : x ∈ outer m k (diameter ρ ((list b t j u).get i)) ((list b t j u).get i).1) :
    dist (position (Signal.step F j) x) (loc F.ratio.val (scene t) (atom b t j u i)) ≤
      ρ.val * unit F.ratio.val (scene t) (atom b t j u i) := by
  rw [get] at h hx
  have he := close h hx
  unfold labels Book.labels at he
  rw [Cut.label_loc,Short.size_eq] at he
  exact he.trans (mul_le_mul_of_nonneg_left (Short.comparison b.unit hb
    F.ratio.property (scene t) _).2 ρ.property.le)

theorem apart (hu : Ready ε t j u) (hb : b.unit.val ≤ 1) (hρ : 2*ρ.val ≤ ε)
    (h : ∀ i : Index (list b t j u), Room m k (diameter ρ ((list b t j u).get i))) :
    Pairwise fun i l => Disjoint
      (outer m k (diameter ρ ((list b t j u).get i)) ((list b t j u).get i).1 : Set Site)
      (outer m k (diameter ρ ((list b t j u).get l)) ((list b t j u).get l).1 : Set Site) := by
  intro i l hil
  have hn : u.toList.Nodup := Multiset.coe_nodup.mp
    (by rw [Multiset.coe_toList]; exact hu.safe.nodup)
  have hv : atom b t j u i ≠ atom b t j u l := fun he =>
    hil ((index b t j u).injective (hn.get_inj_iff.mp he))
  have hs := hu.safe.apart _ (mem i) _ (mem l) hv
  refine Set.disjoint_left.mpr fun x hx hy => ?_
  have h₁ := located (h i) hb hx
  have h₂ := located (h l) hb hy
  have hr := mul_le_mul_of_nonneg_right hρ (add_nonneg
    (Magnetic.Word.Geometry.unit_pos F.ratio.property (scene t) (atom b t j u i)).le
    (Magnetic.Word.Geometry.unit_pos F.ratio.property (scene t) (atom b t j u l)).le)
  apply hs.not_ge
  refine (Collision.Ring.radius_le_two_norm _).trans ?_
  rw [← dist_eq_norm]
  rw [dist_comm] at h₁
  linarith only [hr,h₁,h₂,dist_triangle (loc F.ratio.val (scene t) (atom b t j u i))
    (position (Signal.step F j) x) (loc F.ratio.val (scene t) (atom b t j u l))]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Absolute
end
