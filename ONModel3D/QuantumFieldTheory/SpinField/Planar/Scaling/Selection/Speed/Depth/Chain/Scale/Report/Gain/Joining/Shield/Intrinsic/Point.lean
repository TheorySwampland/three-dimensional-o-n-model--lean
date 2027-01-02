module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Intrinsic.Refined
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Room.Around
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Build

/-! At a location outside the point cores, the actual density depends only on its set of old items. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace.Component.Intrinsic

open Network Network.Flow Finset MeasureTheory
open Network.Flow.Mark.Tree (nodes mem_nodes nodes_join)
open Network.Flow.Room (Proper Buffered Ample)
open Acceleration.Start
open Acceleration.Start.Transfer (Values)
open Diamond (Gate Branch Adjacent)
open scoped Classical

variable {κ : Type} {F : Frame κ} {T : Tuning κ} {q : Flow.Sphere}
    {w z : Flow.Family} {i j : Item} {n m : ℕ} {g h : Gate F q}
    {W : Values}
open QFTInfra.Foundation (Point)
open Room (Avoids)
variable {d : ℕ} {o : F.Tables}
set_option maxHeartbeats 950000

theorem populated (he : nodes w = nodes z) (hw : w.1 ≠ 0) : z.1 ≠ 0 := by
  let j : Fin w.1 := ⟨0,Nat.pos_of_ne_zero hw⟩
  have hj : w.2 j ∈ nodes z := he ▸ mem_nodes.mpr ⟨j,rfl⟩
  obtain ⟨i,_⟩ := mem_nodes.mp hj
  exact Nat.ne_of_gt (Fin.pos i)

theorem unpopulated (he : nodes w = nodes z) (hw : w.1 = 0) : w = z := by
  have hz : z.1 = 0 := Classical.byContradiction fun hn => populated he.symm hn hw
  rcases w with ⟨k,f⟩
  rcases z with ⟨l,g⟩
  change k = 0 at hw
  change l = 0 at hz
  subst k l
  exact congrArg (Sigma.mk 0) (funext fun i => Fin.elim0 i)

theorem clearance_le (he : nodes w = nodes z) (hw : w.1 ≠ 0) (y : Point 2) :
    clearance w y ≤ clearance z y := by
  refine Room.clearance_ge (populated he hw) fun j => ?_
  have hj : z.2 j ∈ nodes w := he.symm ▸ mem_nodes.mpr ⟨j,rfl⟩
  obtain ⟨i,hi⟩ := mem_nodes.mp hj
  rw [← hi]
  exact Room.clearance_le y i

theorem around (F : Frame κ) (n : ℕ) (he : nodes w = nodes z) (y : Point 2) :
    F.around n w y = F.around n z y := by
  by_cases hw : w.1 = 0
  · rw [unpopulated he hw]
  have hc := le_antisymm (clearance_le he hw y) (clearance_le he.symm (populated he hw) y)
  rw [Frame.around,Frame.around,hc]

theorem avoids {y : Point 2} (he : nodes w = nodes z) (hw : Avoids F T w y) :
    Avoids F T z y := by
  intro j hj
  have hm : z.2 j ∈ nodes w := he.symm ▸ mem_nodes.mpr ⟨j,rfl⟩
  obtain ⟨i,hi⟩ := mem_nodes.mp hm
  rw [← hi] at hj ⊢
  exact hw i hj

variable [MeasurableSpace κ]

structure Material (M : Motor F T d o) (W : Values) : Prop where
  fit : Fit F
  placement : Slot.Placement F (1/3)
  ample : Ample F T F.bound
  identical : Symmetric F W
  point : ∀ w z : Flow.Family, Proper F w → Proper F z → nodes w = nodes z →
    ∀ y : Point 2, Avoids F T w y → ∀ p : Fin d,
      M.density.form W (w,F.around T.fine w y,p) = M.density.form W (z,F.around T.fine z y,p)

theorem material {ι : Type} [Fintype κ] [DiscreteMeasurableSpace κ]
    [Nonempty κ] [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    {V : Values} (s : F.Solvable ι T d o V) (hf : Fit F) (hp : Slot.Placement F (1/3))
    (ht : Ample F T F.bound) (hW : Symmetric F W) : Material s.motor W := by
  refine ⟨hf,hp,ht,hW,?_⟩
  intro w z hw hz he y hy p
  have h₁ := ht.margins.entry hf hw.legal hy
  have h₂ := ht.margins.entry hf hz.legal (avoids he hy)
  rw [← around F T.fine he y] at h₂ ⊢
  exact refined p hf hp ht hW (F.charge s.column rfl) rfl (F.clamp s.twin rfl) rfl
    (F.climb s.steady T.finer s.fine s.fine') rfl (Room.around_power _ _ _ _)
      hw.tuned hz.tuned h₁ h₂ he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace.Component.Intrinsic
end
