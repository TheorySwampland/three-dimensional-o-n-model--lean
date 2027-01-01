module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Seam.Position
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Passage.Price

/-! Cutting a marked sphere leaves the inside in its registration cell. The outside inherits the original support and that one cell. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start

open Network Network.Flow
open scoped Classical

variable {V G H : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup H] [NormedSpace ℝ H]
    {k l m n : ℕ}

namespace Seam

open Filter MeasureTheory Set
open Letter.Period.Magnetic (N normal)
open scoped Topology NNReal


open Network.Flow.Room
open Support (Carrier Fiber)
open QFTInfra.Foundation (Point radius)
open Stress.Fixed.Construction.Mesh.Root (embed)

variable {κ : Type} {F : Frame κ} {T : Tuning κ} {q : Flow.Sphere}
    {r u K c : ℝ} {w v : Flow.Family} {X : Finset Site} {a : Wide}

open Transfer (Pair)
open Transfer.Shell (Root)

variable {p : Root} {Y : Finset Site} {x : Site} {s : Flow.Sphere}
    {b : Pair F} {a₀ : Wide}


variable (hf : Fit F) (hw : Carrier F u r X p.2.2) (hm : IsMark p.2.2 p.2.1)

include hf hw hm

theorem pane (k : Bool) : Pane F k (half F k p).1 (sphere F p) :=
  (show Proper F p.2.2 from ⟨hw.1,hw.2.1⟩).half hf hm (0 : Fin 1) k

theorem pair_count (b : Pair F) :
    count (inner F b p).2 + count (outer F b p).2 + 1 = count p.2.2.2 := by
  obtain ⟨i,hi⟩ := cut_at hf hw.1 hm
  rw [inner,outer,Motor.capped,Motor.capped,count_join,count_join,
    Pattern.count_at,Pattern.count_at,add_zero,add_zero]
  exact hi.count

theorem price_split (b : Pair F) (c : ℝ) :
    c * (Transfer.amount c (inner F b p) * Transfer.amount c (outer F b p)) = Transfer.amount c p.2.2 := by
  rw [Transfer.amount,Transfer.amount,Transfer.amount,← pow_add,← pow_succ',pair_count hf hw hm]

theorem support (hp : Slot.Placement F (1/3)) (b : Pair F) :
    Carrier F u r {label F u r X p} (inner F b p) ∧ Carrier F u r X (outer F b p) := by
  obtain ⟨i,hi⟩ := cut_at hf hw.1 hm
  obtain ⟨hx,hj⟩ := registration hf hw hm
  exact ⟨Passage.inner hi hf hp hw hj b.1,Passage.outer hi hf hp hw hj hx b.2⟩

theorem retained (hp : Slot.Placement F (1/3)) (b : Pair F)
    (hy : Carrier F u r Y p.2.2) :
    Carrier F u r (insert (label F u r X p) Y) (outer F b p) := by
  obtain ⟨i,hi⟩ := cut_at hf hw.1 hm
  exact Passage.outer hi hf hp (hy.enlarge le_rfl (Finset.subset_insert ..))
    (registration hf hw hm).2 (Finset.mem_insert_self ..) b.2

end Seam

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start
end
