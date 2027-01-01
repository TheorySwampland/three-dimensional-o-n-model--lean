module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Channel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Algebra

/-! Act on Borel test tables. Each output functional is normal, and its action only uses the specified set of reachable diagrams. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start

open Network Network.Flow
open scoped Classical

variable {V G H : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup H] [NormedSpace ℝ H]
    {k l m n : ℕ}

namespace Transfer

open Filter MeasureTheory Set
open Letter.Period.Magnetic (N normal)
open scoped Topology

variable {P Q R : Type} [MeasurableSpace P] [MeasurableSpace Q] [MeasurableSpace R]

abbrev Map (P Q : Type) [MeasurableSpace P] [MeasurableSpace Q] :=
  Table.Map Q →L[ℝ] Table.Map P

def atRow (x : P) : Map P Q →L[ℝ] (Table.Map Q →L[ℝ] ℝ) :=
  ContinuousLinearMap.compL ℝ _ _ _ (Table.eval x)

theorem atRow_apply (x : P) (D : Map P Q) (g : Table.Map Q) :
    atRow x D g = D g x := rfl

def Normal (D : Map P Q) := ∀ x, atRow x D ∈ normal Q

def Supported (S : P → Q → Prop) (D : Map P Q) :=
  ∀ x (g : Table.Map Q), (∀ y, S x y → g y = 0) → D g x = 0

def allowed (S : P → Q → Prop) : Submodule ℝ (Map P Q) where
  carrier := {D | Normal D ∧ Supported S D}
  zero_mem' := ⟨fun x => by rw [map_zero]; exact (normal Q).zero_mem,fun _ _ _ => rfl⟩
  add_mem' := by
    rintro D E ⟨hd,hs⟩ ⟨he,ht⟩
    refine ⟨fun x => ?_,fun x g hg => ?_⟩
    · rw [map_add]
      exact (normal Q).add_mem (hd x) (he x)
    change D g x + E g x = 0
    rw [hs x g hg,ht x g hg,add_zero]
  smul_mem' := by
    rintro a D ⟨hd,hs⟩
    refine ⟨fun x => ?_,fun x g hg => ?_⟩
    · rw [map_smul]
      exact (normal Q).smul_mem a (hd x)
    change a * D g x = 0
    rw [hs x g hg,mul_zero]

theorem closed (S : P → Q → Prop) : IsClosed (allowed S : Set (Map P Q)) := by
  have hn : IsClosed {D : Map P Q | Normal D} := by
    simp only [Normal,Set.ofPred_forall]
    exact isClosed_iInter fun x => (N.closed Q).preimage (atRow x).continuous
  refine hn.inter (show IsClosed {D : Map P Q | Supported S D} from ?_)
  simp only [Supported,Set.ofPred_forall]
  refine isClosed_iInter fun x => isClosed_iInter fun g => isClosed_iInter fun _ => ?_
  exact isClosed_eq (((ContinuousLinearMap.apply ℝ ℝ g).comp (atRow x)).continuous)
    continuous_const

end Transfer

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start
end
