module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Kernel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Final.Separate

/-! The columns of the inverse separate on mutually compatible regions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal

open Reference Finset
open Acceleration.Register
open Vacuum (blocks cover)
open scoped Classical Topology


open Vacuum (pieces distant)
open Translation.Packet (Reading labels packets mem_packets total value)
open Stress.Fixed.Construction.Mesh.Root
open Shield.Frontier.Letter (Mesh Register)
open Precision.Count (Connected)
open scoped Classical Topology
open Real (exp)
open Filter Metric

variable {m j n N ℓ k p : ℕ} {H r u δ s B c v : ℝ} {t : ℂ}
    {U U' : ℕ → Finset Site} {M X W : Finset Site}
    {D S P V : Finset (Finset Site)} {z b : Reading}
    {q q' : ℂ → Reading} {w : ℕ → Finset Site → ℂ}
    {R : Register Site}

open Translation.Packet (allowance capacity weight)
open Precision.Count (constant fee fee_pos degree neighbors)
variable {L D₀ a K C κ ρ : ℝ}

variable {g : Finset Site → ℂ}

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {a₀ : Finset Site → ℂ} {f : Finset Site → E} {Y Z : Finset Site}

open Reference.Gas (difference)
variable {X₀ : Finset Site}



variable {P₀ Q A₀ B₀ : Finset Site}

theorem union_iff (hd : Disjoint X Y) (hp : P₀ ⊆ X) (hq : Q ⊆ Y)
    (ha : A₀ ⊆ X) (hb : B₀ ⊆ Y) : P₀ ∪ Q = A₀ ∪ B₀ ↔ P₀ = A₀ ∧ Q = B₀ := by
  obtain ⟨he,hf⟩ := Shield.Final.members hd hp hq
  obtain ⟨he',hf'⟩ := Shield.Final.members hd ha hb
  constructor
  · intro hh
    rw [hh,he'] at he
    rw [hh,hf'] at hf
    exact ⟨he.symm,hf.symm⟩
  rintro ⟨rfl,rfl⟩
  rfl

theorem column_union (hH : 0 ≤ H) (hd : (lattice H).Apart X Y)
    (hp : P₀ ⊆ X) (hq : Q ⊆ Y) (hr : Regular t (gas H z) (X ∪ Y)) :
    column t (gas H z) (X ∪ Y) (P₀ ∪ Q) =
      column t (gas H z) X P₀ * column t (gas H z) Y Q := by
  refine Shield.Final.divide_union (f := basis (P₀ ∪ Q)) (l := basis P₀) (r := basis Q)
    (LinearMap.mul ℂ ℂ) (Shield.Final.disjoint hd) (Shield.Final.multiplicative hH hd z) hr ?_
  intro A ha B hb
  change basis (P₀ ∪ Q) (A ∪ B) = basis P₀ A * basis Q B
  simp only [basis,union_iff (Shield.Final.disjoint hd) hp hq ha hb]
  by_cases h : P₀ = A <;> simp [h]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal
end
