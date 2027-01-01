module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Register.Payment.Atom

/-! Sum the inverse-cardinality charge over the marks of each object before paying for its children. -/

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


open Real (exp)

theorem sum_atoms (S : Objects) (f : Atom → ℝ) :
    ∑ i ∈ atoms S, f i = ∑ X ∈ S, ∑ x ∈ X, f (X,x) := by
  have hd : (S : Set Region).PairwiseDisjoint
      (fun X => X.image fun x => (X,x)) := by
    intro X _ Y _ hn
    refine disjoint_left.mpr fun i hx hy => ?_
    obtain ⟨x,_,rfl⟩ := mem_image.mp hx
    obtain ⟨y,_,he⟩ := mem_image.mp hy
    exact hn (congrArg Prod.fst he.symm)
  rw [atoms,sum_biUnion hd]
  refine sum_congr rfl fun X _ => sum_image ?_
  exact fun x _ y _ h => congrArg Prod.snd h

theorem sum_unit (w : Region → ℝ) (X : Region) (hx : X.Nonempty) :
    ∑ x ∈ X, unit w (X,x) = w X := by
  simp only [unit,sum_const,nsmul_eq_mul,← mul_assoc]
  rw [mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (card_pos.mpr hx).ne'),one_mul]

theorem unit_nonneg {w : Region → ℝ} (hw : ∀ X, 0 ≤ w X) (i : Atom) :
    0 ≤ unit w i := mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (hw _)

theorem contribution_bound (m : ℕ) (X : Region) (hx : X.Nonempty)
    {w : Region → ℝ} (hw : ∀ X, 0 ≤ w X) (y : Site) :
    (∑ x ∈ X, if y ∈ label m (X,x) then unit w (X,x) else 0) ≤
      ∑ i ∈ Block.tile 0 m y, if i ∈ X then w X else 0 := by
  by_cases he : ∃ i ∈ Block.tile 0 m y, i ∈ X
  · obtain ⟨i,hi,hx'⟩ := he
    refine le_trans (b := w X) ?_ ?_
    · refine le_trans ?_ (sum_unit w X hx).le
      exact sum_le_sum fun x _ => by split; exact le_rfl; exact unit_nonneg hw _
    refine le_trans ?_ (single_le_sum (f := fun j => if j ∈ X then w X else 0)
      (fun _ _ => ite_nonneg (hw X) le_rfl) hi)
    rw [ite_eq_left hx']
  refine le_trans (b := 0) ?_ (sum_nonneg fun _ _ => ite_nonneg (hw X) le_rfl)
  refine (sum_eq_zero fun x h => ite_eq_right ?_).le
  intro hy
  rw [label] at hy
  split at hy
  · exact he ⟨x,Block.mem_tile.mpr (mem_singleton.mp hy).symm,h⟩
  obtain ⟨z,hz,hzy⟩ := mem_image.mp hy
  exact he ⟨z,Block.mem_tile.mpr hzy,hz⟩

theorem payment_bound (hs : ∀ X ∈ S, Precision.Count.Connected H X) (m : ℕ)
    {w : Region → ℝ} (hw : ∀ X, 0 ≤ w X) (y : Site) :
    (∑ i ∈ atoms S with y ∈ label m i, unit w i * exp (2*(i.1.card:ℝ))) ≤
      ∑ x ∈ Block.tile 0 m y, ∑ X ∈ S with x ∈ X, w X * exp (2*(X.card:ℝ)) := by
  simp only [sum_filter]
  rw [sum_atoms,sum_comm (s := Block.tile 0 m y)]
  refine sum_le_sum fun X hx => ?_
  have he := contribution_bound (w := fun Y => w Y * exp (2*(Y.card:ℝ)))
    m X (hs X hx).1 (fun Y => mul_nonneg (hw _) (Real.exp_pos _).le) y
  simpa only [unit,mul_assoc] using he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Draw
end
