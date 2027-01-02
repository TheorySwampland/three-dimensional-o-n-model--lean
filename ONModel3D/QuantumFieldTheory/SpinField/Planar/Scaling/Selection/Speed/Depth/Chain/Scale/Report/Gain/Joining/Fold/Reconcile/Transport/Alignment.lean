module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Reconcile.Transport.Center
import Mathlib.Tactic.Linarith

/-! A shifted child uses the same common parent as the original word. Its reference distance is unchanged, so the calibration of the parent still applies. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Transport

open Critical Filter Finset Real TreeJet WordJet PowerSeries Reference
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Survey (extentBox Index)
open Network
open Network.Flow.Mark (Book)
open Contact (Words marks)
open Magnetic.Word.Geometry (Ready)
open scoped Classical Topology

variable {A : Type} [Fintype A] {m g j B k : ℕ}
    {K : Channel (width m) A} {hc : Meet.Mixing.Interior K}
    {ρ R : Spacing} {α : ℝ} {a a' : Signal.Mark}
    {w w' : List Signal.Mark}
    {κ : Type} {F : Network.Flow.Frame κ} {b : Book κ} {t : F.Tone} {u : Words t}

open Exchange.Rounding (raised)
open Exchange.Assembly (Arrangement)
open Layout (diameter)
variable [Nonempty A]

set_option maxHeartbeats 1400000 in
theorem alignment (hr : Adjust.Geometry F b m g 1 B R ρ α)
    (h : Expense.Record K g j (marks b t j u))
    (hp : Position K g (j+1) ρ (marks b t (j+1) u) w') (hu : Ready α t j u) :
    Arrangement K g j ρ (marks b t j u) w' ((raised b j u).trans hp.index) := by
  let e := (raised b j u).trans hp.index
  refine ⟨fun i => ?_,fun i r h => hp.different _ _ (e.injective.ne h)⟩
  obtain ⟨_,hl,hh,hc⟩ := Exchange.Rounding.aligned hr.width_eq hu i
  have hn := hp.close (raised b j u i)
  have ht := congrArg Prod.fst hn.1
  have he := congrArg Prod.snd hn.1
  rw [ht] at hl hh
  have h₁ : ‖((marks b t (j+1) u).get (raised b j u i)).1 -
      width m • ((marks b t j u).get i).1‖ ≤ (width m:ℝ) := by
    rw [Target.at_index (Contact.ready_next hu),Target.at_index hu,Exchange.Rounding.atom_eq]
    exact centers (Exchange.Rounding.mesh hr.width_eq j) _
  have hd : ‖(w'.get (e i)).1 - width m • ((marks b t j u).get i).1‖ ≤ 2*(width m:ℝ) := by
    have h₂ := (norm_sub_rev ..).trans_le hn.2
    have h₃ : (2:ℝ) ≤ width m := by exact_mod_cast (show 2 ≤ width m from h.base)
    exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
      ((add_le_add (h₂.trans h₃) h₁).trans_eq (two_mul _).symm)
  have hρ : ρ.val ≤ 1/4 := by linarith only [hr.small,hr.sensor]
  have hwide : 4*diameter ρ (w'.get (e i)) ≤ (w'.get (e i)).2.1 := by
    have hx := (Layout.diameter_le ρ (w'.get (e i))).trans
      (mul_le_mul_of_nonneg_right hρ (Nat.cast_nonneg _))
    exact_mod_cast (by linarith only [hx] :
      4*(diameter ρ (w'.get (e i)):ℝ) ≤ ((w'.get (e i)).2.1:ℝ))
  exact ⟨Exchange.raised h hp.record i (e i) (hp.site _) hr.gap hd hl,hd,⟨hl,hh,hwide⟩,
    hc.trans he,hp.space _,hp.large _⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Transport
end
