module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Site.Cost.Scene
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Contact.Survey
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Apply the cover first on the canonical ordered stencil and then on the actual rounded survey list. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.SiteData.Cost

open Critical Network
open QFTInfra.Foundation (Point radius)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open Stress.Geometry (radius_smul)
open Network.Diagram (radius_triangle radius_distance_comm)
open Magnetic.Word.Geometry (scene Ready)
open Network.Flow.Mark (Book)
open Seed (Stencil)
open Survey (Index)
open scoped Classical

variable {κ : Type} {F : Flow.Frame κ} {b : Book κ} {t : F.Tone} {w : Contact.Words t}
    {m g j : ℕ} {ε a : ℝ}

def enlargement (m g : ℕ) (τ : Spacing) := 4*factor m g τ+1

theorem enlargement_pos (m : ℕ) (hg : 0 < g) (τ : Spacing) :
    0 < enlargement m g τ :=
  add_pos (mul_pos (by norm_num) (factor_pos m hg τ)) one_pos

def volumePrice (F : Flow.Frame κ) (H : ℝ) := (H+1)^3 * charge F (span F H)

theorem volumePrice_nonneg (F : Flow.Frame κ) {H : ℝ} (hH : 0 ≤ H) :
    0 ≤ volumePrice F H :=
  mul_nonneg (by positivity) (charge_pos _ (span_ge F hH)).le

def Fits (F : Flow.Frame κ) (t : F.Tone) (m g : ℕ) (τ : Spacing) (z : List Signal.Mark) :=
  (∀ i : Index z, 128 ≤ scale m g (z.get i)) →
    Volume.omega (center ∘ z.get) (scale m g ∘ z.get)
        (Volume.diameter (center ∘ z.get) (scale m g ∘ z.get)) ≤
      volumePrice F (enlargement m g τ) * F.size t

set_option maxHeartbeats 800000 in
theorem survey (hm : F.period = (width m:ℝ)) (hτ : b.unit.val ≤ 1)
    (hg : 0 < g) (hw : Geometry.Ready ε t j w) :
    Fits F t m g b.unit (Contact.marks b t j w) := by
  rw [Contact.marks,Stencil.code b.unit t w hm j hw.safe]
  intro hh
  let s := Stencil.drawn b.unit t w
  let V := s.order m j
  let a := (width m:ℝ)^j
  let H := enlargement m g b.unit
  let u := Signal.shift F.ratio.val (scene t)
  have ha : 0 < a := pow_pos (F.period_pos.trans_eq hm) _
  have h (i : Index V) : scale m g (V.get i) ≤ a*F.period ∧
      ∃ k, start t a k ≤ H*scale m g (V.get i) ∧
        radius (center (V.get i) - origin t a u k) ≤ H*scale m g (V.get i) := by
    let v := Layout.route s m j i
    have hp := hw.safe.allowed _ (Multiset.mem_toList.mp (List.get_mem _ v))
    refine owns b.unit hτ hg ha hp (hh i) ?_ (Layout.rounded s m j i)
    have hf := Layout.floor s m j i
    dsimp only [Layout.size,s,Stencil.drawn] at hf
    rw [Short.size_eq] at hf
    exact hf
  have hc : Covered (center ∘ V.get) (scale m g ∘ V.get) (origin t a u) (start t a) H :=
    fun i => (h i).2
  exact hc.price ha (enlargement_pos m hg b.unit).le
    (fun i => (by norm_num : (0:ℝ) < 128).trans_le (hh i)) (fun i => (h i).1)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.SiteData.Cost
end
