module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Register.Payment.Contact

/-! Keep exactly the encoded attached packets in the larger alphabet, including its empty element. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Draw

open Finset Reference
open Acceleration.Register (Geometry lattice)
open Translation.Packet (packets mem_packets grid capacity grid_capacity)
open Translation.Vacuum (edges hits distant)
open Shield.Frontier.Letter (Mesh Register Attached)
open Stress.Fixed.Construction.Mesh.Root
open Precision.Partition (Region Objects Grouped payment value)
open scoped Classical

variable {m n L j : ℕ} {H r u δ B a K z ℓ : ℝ}
    {S P D V T : Objects} {M X : Region} {p q : Marked}
    {R : Register Site} {v : ℕ → ℝ}


def empty : Marked := ⟨∅,fun X => (notMem_empty _ X.property).elim⟩

def eligible (m : ℕ) (H : ℝ) (S D : Objects) (M : Region) :=
  (attached m H S M).filter fun p => p.1 ∈ packets H D

theorem empty_mem (m : ℕ) (H : ℝ) (S D : Objects) (M : Region) :
    empty ∈ eligible m H S D M := by
  refine mem_filter.mpr ⟨mem_attached.mpr ⟨empty_subset _,?_⟩,mem_packets.mpr
    ⟨empty_subset _,fun _ h => (notMem_empty _ h).elim,fun _ h => (notMem_empty _ h).elim⟩⟩
  exact fun _ h hn => (hn.ne_empty (subset_empty.mp h)).elim

theorem code_empty : code empty = ∅ := image_empty _

def pull (A : Finset Marked) (f : Marked → ℝ) (V : Finset Atom) :=
  if h : V ∈ A.image code then f (mem_image.mp h).choose else 0

theorem pull_code {A : Finset Marked} (hp : p ∈ A) (f : Marked → ℝ) :
    pull A f (code p) = f p := by
  have h := mem_image_of_mem code hp
  rw [pull,dite_eq_left h,code_injective (mem_image.mp h).choose_spec.2]

theorem pull_empty (m : ℕ) (H : ℝ) (S D : Objects) (M : Region) (f : Marked → ℝ) :
    pull (eligible m H S D M) f ∅ = f empty := by
  rw [← code_empty,pull_code (empty_mem ..)]

theorem coded (w : Region → ℝ) (f : Marked → ℝ) :
    (∑ p ∈ attached m H S M, price p.1 * ((∏ X ∈ p.1, w X) *
        if p.1 ∈ packets H D then f p else 0)) =
      ∑ V ∈ accepted m H S M, (∏ i ∈ V, unit w i) * pull (eligible m H S D M) f V := by
  let A := eligible m H S D M
  have hi : A.image code ⊆ accepted m H S M := by
    intro V hV
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hV
    exact accepted_code (mem_filter.mp hp).1
  let b (V : Finset Atom) := (∏ i ∈ V, unit w i) * pull A f V
  have he : (∑ V ∈ A.image code, b V) = ∑ V ∈ accepted m H S M, b V := by
    refine sum_subset hi fun V _ hn => ?_
    unfold b
    rw [pull,dite_eq_right hn,mul_zero]
  refine Eq.trans ?_ he
  rw [sum_image code_injective.injOn]
  change _ = ∑ p ∈ (attached m H S M).filter (fun p => p.1 ∈ packets H D), b (code p)
  rw [sum_filter]
  refine sum_congr rfl fun p hp => ?_
  by_cases hx : p.1 ∈ packets H D
  · unfold b
    rw [ite_eq_left hx,ite_eq_left hx,code_price,pull_code
      (show p ∈ A from mem_filter.mpr ⟨hp,hx⟩),mul_assoc]
  rw [ite_eq_right hx,ite_eq_right hx,mul_zero,mul_zero]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Draw
end
