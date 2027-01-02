module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Word
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet.Direction

/-! A reader may change away from the old words accompanied by a bounded number of new atoms. The empty old word accounts for the pure terminal templates. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Measure

open Network Network.Flow Network.Flow.Mark
open WordJet (Direction)
open scoped Classical

variable {L L' : Space Direction →ₗ[Direction] Direction}
    {O : Multiset Flow.Mark.Leg → Prop} {P : ℕ}
    {X : Space Direction} {w v : Multiset Flow.Mark.Leg}

def Agrees (L L' : Space Direction →ₗ[Direction] Direction)
    (O : Multiset Flow.Mark.Leg → Prop) (P : ℕ) : Prop :=
  ∀ w : Multiset Flow.Mark.Leg, O w ∨ w = 0 → ∀ u : Multiset Flow.Mark.Leg, u.card ≤ P →
    L' ((w+u).map (token Direction)).prod = L ((w+u).map (token Direction)).prod

def Supported (O : Multiset Flow.Mark.Leg → Prop) (X : Space Direction) : Prop :=
  X ∈ Submodule.span Direction (Set.range (fun w : {w : Multiset Flow.Mark.Leg // O w ∨ w = 0} =>
    (w.val.map (token Direction)).prod))

theorem supported (h : O w ∨ w = 0) : Supported O (w.map (token Direction)).prod :=
  Submodule.subset_span (Set.mem_range_self (⟨w,h⟩ :
    {w : Multiset Flow.Mark.Leg // O w ∨ w = 0}))

theorem supported_one (O : Multiset Flow.Mark.Leg → Prop) : Supported O 1 := by
  simpa only [Multiset.map_zero,Multiset.prod_zero] using supported (O := O) (w := 0) (Or.inr rfl)

theorem Agrees.product (h : Agrees L L' O P) (hx : Supported O X) (hv : v.card ≤ P) :
    L' ((v.map (token Direction)).prod * X) = L ((v.map (token Direction)).prod * X) := by
  unfold Supported at hx
  induction hx using Submodule.span_induction with
  | mem Y hy =>
    obtain ⟨⟨w,hw⟩,rfl⟩ := hy
    rw [mul_comm,← Multiset.prod_add,← Multiset.map_add]
    exact h w hw v hv
  | zero => rw [mul_zero,map_zero,map_zero]
  | add y z _ _ hy hz => rw [mul_add,map_add,map_add,hy,hz]
  | smul r y _ hy => rw [mul_smul_comm,map_smul,map_smul,hy]

theorem Agrees.read (h : Agrees L L' O P) (hx : Supported O X) : L' X = L X := by
  simpa only [Multiset.map_zero,Multiset.prod_zero,one_mul] using
    h.product (v := 0) hx (Nat.zero_le _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Measure
end
