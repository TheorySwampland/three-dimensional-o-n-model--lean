module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Measure.Letter
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Room.Conditions
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Room.Fragment
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Near a clear insertion, any old printed point inside the new sphere belongs to a chain with at least that radius. These exceptional points can therefore be counted at a single scale. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Measure

open Network Network.Flow Network.Flow.Mark
open WordJet (Direction)
open QFTInfra.Foundation (Point radius)
open Magnetic.Word.Geometry (Ready)
open Limb (lettersAt)
open Contact (Words)
open scoped Classical

variable {κ : Type} {F : Frame κ} {b : Book κ} {t : F.Tone} {j P : ℕ}
    {z : Point 2} {ε R : ℝ} {u : Words t} {w : Multiset Leg}
    {O : Multiset Leg → Prop}
    {L L' : Space Direction →ₗ[Direction] Direction}

open Critical (Spacing)
open Magnetic.Word.Geometry (Allowed scene)
open Flow.Mark.Tree (data item item_draw)
open Flow.Slot (shrinkBy)
variable {v v₀ v₁ : Flow.Family} {i h : Item} {q : Leg} {d B : ℝ} {τ : Spacing}
    {a : Cut.Atom (Contact.form t)} {p : ℕ}

theorem AtScale.range (hi : AtScale τ B i q d) (hB : 1 ≤ B) :
    i.first ≤ d ∧ d ≤ i.last B ∧ radius (i.center-q.1) ≤ 4*d := by
  rcases i with y | ⟨z,r,n⟩
  · obtain ⟨rfl,rfl⟩ := hi
    refine ⟨le_rfl,le_rfl,?_⟩
    change radius (q.1-q.1) ≤ _
    rw [Room.radial_zero]
    exact mul_nonneg (by norm_num) q.2.1.property.le
  obtain ⟨j,hj,rfl,hu,y,hy,he⟩ := hi
  have hp := mul_nonneg r.property.le (pow_nonneg (zero_le_one.trans hB) j)
  refine ⟨le_mul_of_one_le_right r.property.le (one_le_pow₀ hB),
    mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hB hj) r.property.le,?_⟩
  change radius (z-q.1) ≤ _
  rw [radius_flip,he,add_sub_cancel_left,Stress.Geometry.radius_smul hp,mul_comm 4]
  exact mul_le_mul_of_nonneg_left hy hp

theorem Appears.large {g : Sphere} (h : Appears τ F.ratio.val v q d)
    (hF : 4 ≤ F.protect) (hc : Room.ClearAt F v g) (hs : radius (q.1-g.1) ≤ g.2.val) :
    g.2.val ≤ d := by
  obtain ⟨l,hl⟩ := h
  obtain ⟨h₀,h₁,h₂⟩ := hl.range F.ratio_ge
  rcases hc.clear l with ha|ha
  · have hp := (v.2 l).last_pos F.ratio_ge
    have hh := Room.triangle (v.2 l).center q.1 g.1
    linarith only [ha,hh,hs,h₁,h₂,mul_le_mul_of_nonneg_right hF hp.le]
  have hh := (v.2 l).hole_le (show 1 ≤ F.protect by linarith only [hF])
  exact ((le_add_of_nonneg_left (Room.radial_pos _ _)).trans ha.le).trans (hh.trans h₀)

theorem scaled_apart (hu : Ready ε t j u) (a : Spacing)
    {i h : Cut.Atom (Contact.form t)} (hi : i ∈ u) (hh : h ∈ u) (hne : i ≠ h) :
    ε*(a.val*scale t i + a.val*scale t h) <
      radius ((resizeLeg a (lettersAt b t i)).1 - (resizeLeg a (lettersAt b t h)).1) := by
  have hv := hu.safe.apart i hi h hh hne
  change ε*_ < radius (a.val • (lettersAt b t i).1 - a.val • (lettersAt b t h).1)
  rw [← smul_sub,Stress.Geometry.radius_smul a.property.le,← mul_add,mul_left_comm]
  unfold lettersAt Book.labels
  rw [Cut.label_loc,Cut.label_loc]
  exact mul_lt_mul_of_pos_left hv a.property

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Measure
end
