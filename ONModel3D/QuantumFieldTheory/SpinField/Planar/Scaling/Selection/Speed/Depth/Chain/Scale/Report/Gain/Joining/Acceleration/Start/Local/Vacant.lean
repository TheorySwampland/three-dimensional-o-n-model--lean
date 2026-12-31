module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Local.Measurable

/-! The test of whether the new sphere misses all protected bands is measurable before choosing any template. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start

open Network Network.Flow
open scoped Classical

variable {V G H : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup H] [NormedSpace ℝ H]
    {k l m n : ℕ}

namespace Local

open QFTInfra.Foundation (Point radius)
open Network.Volume MeasureTheory Metric Set
open scoped ENNReal

variable {κ : Type} {F : Frame κ} {b : ℝ} {w : Flow.Family} {E : Set Space}

open Critical (Spacing)
open Stress.Geometry (radius_smul)
open Network.Flow.Slot (scale scale_val scale_le_one)
open Letter.Period.Magnetic.Placement (place translate center_shift first_shift marks_shift)
variable {y : Point 2} {a : Spacing}

open Stress.Fixed.Construction.Mesh.Root (nearest phase phase_mem mem_cell measurable_nearest embed)
open Support (Fiber Carrier)
open Letter.Period.Magnetic (N)
variable {X Y : Finset Site} {r u U T : ℝ} {η θ : Wide}

open Letter.Period.Magnetic.Initial.Place (Clear)

def vacant (F : Frame κ) (T b : ℝ) : Set (Flow.Family × Space) :=
  {p | ∀ i, Clear F (WithLp.ofLp p.2,tone F T b p.1 p.2) (p.1.2 i)}

theorem clear_measurable (F : Frame κ) :
    MeasurableSet {p : Sphere × Item | Clear F p.1 p.2} := by
  have hd : Measurable fun p : Sphere × Item => radius (p.2.center-p.1.1) :=
    measurable_radius.comp ((Item.measurable_center.comp measurable_snd).sub
      (measurable_fst.comp measurable_fst))
  have ha : Measurable fun p : Sphere × Item => p.1.2.val :=
    measurable_subtypeVal.comp (measurable_snd.comp measurable_fst)
  exact (measurableSet_lt (ha.add
    (((Item.measurable_last F.ratio.val).comp measurable_snd).const_mul F.protect)) hd).union
    (measurableSet_lt (hd.add ha) ((Item.measurable_hole F.protect).comp measurable_snd))

theorem vacant_measurable (F : Frame κ) (T b : ℝ) : MeasurableSet (vacant F T b) := by
  let q := fun p : Flow.Family × Space => (WithLp.ofLp p.2,tone F T b p.1 p.2)
  have he : Measurable q :=
    ((MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm.measurable.comp measurable_snd).prodMk
      (tone_measurable F T b)
  have hh : vacant F T b = ⋂ n : ℕ,
      ({p : Flow.Family × Space | p.1.1 ≤ n} ∪
        {p | Clear F (q p) (slot p.1 (Nat.pair n 0))}) := by
    ext p
    rw [mem_iInter]
    constructor
    · intro h n
      rcases le_or_gt p.1.1 n with hn|hn
      · exact Or.inl hn
      · right
        simp only [mem_ofPred_eq,slot,Nat.unpair_pair,dite_eq_left hn]
        exact h ⟨n,hn⟩
    intro h i
    have hc := (h i.val).resolve_left (not_le.mpr i.isLt)
    simpa only [mem_ofPred_eq,slot,Nat.unpair_pair,dite_eq_left i.isLt] using hc
  rw [hh]
  refine MeasurableSet.iInter fun n => ?_
  exact (measurableSet_le (measurable_length.comp measurable_fst) measurable_const).union
    ((he.prodMk ((measurable_slot _).comp measurable_fst)) (clear_measurable F))

end Local

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start
end
