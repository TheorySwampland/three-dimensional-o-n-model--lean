module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Zoom.Net
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Estimate one row of new integral ancestors by a net taken at
the corresponding time scale on the retained walk. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Zoom

open Finset
open scoped Classical
open Shield.Lattice (Space axis axis_dist lattice_gap packing size size_pos size_later point)
open Frontier.Letter.Physical.Ancestor (names)
open Stress.Fixed.Construction.Mesh.Root.Block (index width width_pos)

variable {m N ℓ b j q h : ℕ} {r s : ℝ} {f : ℕ → Space} {x : Space}
    {L : Experiment.Layout m} {S : Finset L.Index}

def Follows (L : Experiment.Layout m) (ℓ N b : ℕ) (S : Finset L.Index) (h : ℕ) (r : ℝ) :=
  ∃ f : ℕ → Space, (∀ j < h, dist (f j) (f (j+1)) ≤ 14*r*size m ℓ N b) ∧
    ∀ x ∈ S, ∃ j ≤ h, dist (f j) (point L ℓ N x) ≤ 8*r*size m ℓ N b

def row (L : Experiment.Layout m) (ℓ l : ℕ) (S : Finset L.Index) :=
  S.image fun x => index 0 (Experiment.Layout.radius m ℓ l) (L.position ℓ x)

theorem row_count (hr : 0 < r) (hw : Follows L ℓ N b S h r) (q : ℕ) :
    (row L ℓ (b+q) S).card ≤ (h / (width m)^q + 1) * packingFee r := by
  obtain ⟨f,hf,hx⟩ := hw
  let t := (width m)^q
  let s := size m ℓ N (b+q)
  let I := row L ℓ (b+q) S
  let D := fun i => I.filter fun y => dist (f (i*t)) (Shield.Lattice.axis s y) ≤ (22*r+1)*s
  have hp (i : ℕ) : (D i).card ≤ packingFee r :=
    in_ball hr.le (size_pos ..) _ _ fun _ hu => (mem_filter.mp hu).2
  have hu : I ⊆ (range (h/t+1)).biUnion D := by
    intro y hy
    obtain ⟨x,he,rfl⟩ := mem_image.mp hy
    obtain ⟨j,hj,hx'⟩ := hx x he
    refine mem_biUnion.mpr ⟨j/t,mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right hj)),?_⟩
    refine mem_filter.mpr ⟨hy,?_⟩
    have h₁ : dist (f (j/t*t)) (point L ℓ N x) ≤ 22*r*s := by
      unfold s
      rw [size_later,← Nat.cast_pow]
      exact round hr (size_pos ..) (pow_pos (width_pos _) _) hf hj hx'
    have h₂ : dist (point L ℓ N x)
        (Shield.Lattice.axis s (index 0 (Experiment.Layout.radius m ℓ (b+q)) (L.position ℓ x))) ≤ s := by
      rw [← Shield.Lattice.point_eq]
      exact (Shield.Lattice.locate (L.position ℓ x) (b+q)).le.trans (half_le_self (size_pos ..).le)
    exact (dist_triangle _ (point L ℓ N x) _).trans
      ((add_le_add h₁ h₂).trans_eq (by rw [add_mul,one_mul]))
  refine (card_le_card hu).trans (card_biUnion_le.trans ((sum_le_sum (fun i _ => hp i)).trans_eq ?_))
  rw [sum_const,smul_eq_mul,card_range]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Zoom
end
