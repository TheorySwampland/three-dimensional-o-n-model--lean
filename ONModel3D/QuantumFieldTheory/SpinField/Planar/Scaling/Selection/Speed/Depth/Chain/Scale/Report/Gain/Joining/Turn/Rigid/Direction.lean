module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Rigid.Husk
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Rigid.Weight

/-! Removing a magnetic point divides the old colour sign by precisely its own factor. Restoring it in the shell word restores the input sign. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Rigid

open Finset Network Network.Flow
open QFTInfra.Foundation (Point radius)
open Critical (Spacing)
open Mark.Tree (nodes)
open Mark.Orbit (polarity)
open Recovery.Letter.Restart.Symmetry (Group3 point_linear)
open Calibration.Symmetry
open Scaling.Selection.Letter.Period.Magnetic
open scoped Classical
variable {κ : Type} {F : Frame κ} (R : Rigid) {w v : Flow.Family} {q : Flow.Sphere}
    {n m k : ℕ} {A B : ℝ}
open Room (tag)
open Scaling.Selection.Letter.Period.Magnetic.Initial
open Scaling.Selection.Letter.Period.Magnetic.Recovery.Full (polarity_join)
open Mark.Tree (nodes_join)
open Acceleration.Start.Transfer (shoot)
open Acceleration.Start
open Acceleration.Support (Carrier)
open Shield.Frontier.Letter.Activation.Route.Trace.Component
open Diamond (Gate Ready Natural)
open Network.Flow.Room (MarkAt)
variable {X Y : Finset Site} {u r : ℝ} {T : Tuning κ} {g : Gate F q}
open Transfer (Pair Values openValue)
variable {i j : Pair F} {W V P : Values}
    {d : Transfer.Vector F} {D : Transfer.Dual F}
open Transfer.Bulk (domain display mass ball site_input Size)
open Acceleration.Start.Local (region)
open Network.Volume (Space)
open Recovery.Letter.Restart.Symmetry (site)
open Stress.Fixed.Construction.Mesh.Root (embed)
open MeasureTheory
variable {y y' : Space} {b K : ℝ}
set_option maxHeartbeats 700000
open Room (bottom socket)
open Contact (leg entry)
open Address (report atPoint atMark)
open Network.Flow.Mark.Tree (mem_nodes)
open Acceleration.Support (Fiber slide)
variable {δ : ℝ}
open Room (tag Margins)
open Transfer.Shell (word integrand location density)
variable {ℓ : ℕ} {a : Wide} {i₀ i₁ : Item} {x₀ : Point 2}

theorem sign_tail (g : Group3) (hf : Fit F) (hw : Legal F.protect F.ratio.val w.2)
    (hi : i₀ ∈ points w) :
    polarity g.2 (sift Differs i₀ w) * g.2.sign i₀.color = polarity g.2 w := by
  obtain ⟨hi,h₀⟩ := mem_filter.mp hi
  obtain ⟨a,rfl⟩ := mem_nodes.mp hi
  have hL : Legal F.protect F.ratio.val (sift Differs (w.2 a) w).2 :=
    hw.comp (Room.back Differs (w.2 a) w).injective
  have he : (nodes w).filter (fun i => (w.2 a,i) ∈ Differs) = (nodes w).erase (w.2 a) := by
    ext j
    rw [mem_filter,mem_erase]
    by_cases hj : j ∈ nodes w
    · obtain ⟨l,rfl⟩ := mem_nodes.mp hj
      by_cases hl : l = a
      · subst l
        simp [Differs]
      have hv := Grade.differs hf.one (Room.of_fit hf).large (hw (Ne.symm hl))
      have hn : w.2 l ≠ w.2 a := fun hh => hl (Mark.Tree.injective hf.one F.ratio_ge hw hh)
      exact ⟨fun h => ⟨hn,h.1⟩,fun h => ⟨h.2,hv⟩⟩
    simp [hj]
  have hc : (w.2 a).pin.2.2 = (w.2 a).color := by cases w.2 a <;> rfl
  rw [signs g hf hL,signs g hf hw,sift_nodes,he]
  have hp := prod_erase_mul (nodes w)
    (fun i => if i.marks = 0 then g.2.sign i.pin.2.2 else 1)
    (mem_nodes.mpr ⟨a,rfl⟩)
  rw [ite_eq_left h₀,hc] at hp
  exact hp

theorem husk_sign (g : Group3) (hf : Fit F) (hw : Legal F.protect F.ratio.val w.2)
    (hi : i₀ ∈ points w) (T : Tuning κ) (n : ℕ) :
    polarity g.2 (F.husk T (Flow.root w i₀,n)) = polarity g.2 w := by
  rw [Frame.husk,polarity_join,polarity_join,ring_sign,one_mul]
  have h (q : Flow.Sphere) (c : Fin 2) :
      polarity g.2 (Flow.leaf (q,c)) = g.2.sign c := by
    let _ : Unique (Fin (Flow.leaf (q,c)).1) := inferInstanceAs (Unique (Fin 1))
    rw [polarity,Fintype.prod_unique]
    rfl
  rw [h]
  exact sign_tail g hf hw hi

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Rigid
end
