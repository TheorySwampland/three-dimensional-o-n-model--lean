module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Room.Vacuum
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density.Cover
import Mathlib.Tactic.Linarith

/-! The diagram price of a padded empty word is independent of the sphere, so its pointwise cutoff survives a translation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Integral.Seam

open Network Network.Flow
open QFTInfra.Foundation (Point)
open scoped Classical

variable {κ : Type} {F : Frame κ} {w v : Flow.Family}

theorem zero_eq (h : w.1 = 0) : w = vacant := by
  obtain ⟨n,f⟩ := w
  change n = 0 at h
  subst n
  exact Sigma.ext rfl (heq_of_eq (funext fun i => Fin.elim0 i))

theorem vacant_cost (B : ℝ) (q : Flow.Sphere) :
    expense B (pad vacant q).2 = 2 := by
  refine (Room.vacant_size B q).antisymm ?_
  have hg : 0 ≤ gaps (pad vacant q).2 (breadth B (pad vacant q).2) :=
    Network.Volume.nonneg _ _ _
  have hh := mul_nonneg (gapRate_pos B).le hg
  rw [expense,Fintype.card_fin,Room.count_pad,Room.vacant_count,Nat.cast_zero]
  have h₁ : ((pad vacant q).1:ℝ) = 1 := Nat.cast_one
  rw [h₁]
  linarith only [hh]

def SamePrice (F : Frame κ) (w v : Flow.Family) :=
  F.diagram.amp w = F.diagram.amp v ∧ F.diagram.size w = F.diagram.size v

theorem pad_empty (F : Frame κ) (hw : w.1 = 0) (hv : v.1 = 0)
    (q s : Flow.Sphere) : SamePrice F (pad w q) (pad v s) := by
  rw [zero_eq hw,zero_eq hv]
  constructor
  · change F.cost^(pad vacant q).1 * markPrice F.ratio.val^(count (pad vacant q).2) =
      F.cost^(pad vacant s).1 * markPrice F.ratio.val^(count (pad vacant s).2)
    rw [Room.count_pad,Room.count_pad,pad_size,pad_size]
  exact (vacant_cost F.ratio.val q).trans (vacant_cost F.ratio.val s).symm

open MeasureTheory
open Joint.Density (ChargedAt)

theorem empty_charge {P : Type} [MeasurableSpace P] {a b : P} {σ σ' τ τ' : P → Flow.Family}
    {hτ : Measurable τ} {hτ' : Measurable τ'} {x y : Point 2}
    (hw : (σ a).1 = 0) (hv : (σ' b).1 = 0)
    (hp : SamePrice F (τ a) (τ' b)) (m : ℕ) :
    ChargedAt F m σ (F.diagram.pull τ hτ) a x ↔
      ChargedAt F m σ' (F.diagram.pull τ' hτ') b y := by
  have h := pad_empty F hw hv (F.around m (σ a) x) (F.around m (σ' b) y)
  simp only [ChargedAt,Weight.pull,Function.comp_apply,h.1,h.2,hp.1,hp.2]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Integral.Seam
end
