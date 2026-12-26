module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Spot.List.Edge
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Spot.List.Weight
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Spot.Symmetry

/-! Direct pairing inequalities in the complex covariance unit.
Only the original lists need to be tested for distinct locations. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Spot

open QFTInfra.Foundation

variable {ν : State} {S : LatticeFamily} {z : UnitFn} {μ : FieldLaw 2} {Δ : ℝ}
    {P N : List (Point 2)} {a b : Point 2}

theorem list_remove_power (h : Input ν S z μ Δ) (hu : UnitCovariance μ Δ)
    (hi : ((a::P) ++ N).Nodup) :
    list ν z (a::P) N ≤ ∑ j : Fin N.length,
      powerKernel Δ a (N.get j) * list ν z P (N.eraseIdx j.val) := by
  refine (list_remove h hi).trans_eq (Finset.sum_congr rfl fun j _ => ?_)
  rw [list_pair h hu ((List.nodup_append.mp hi).2.2 a List.mem_cons_self _ (N.get_mem j))]

theorem list_edge_power (h : Input ν S z μ Δ) (hu : UnitCovariance μ Δ)
    (hi : ((a::P) ++ b::N).Nodup) :
    |list ν z (a::P) (b::N) - powerKernel Δ a b * list ν z P N| ≤
      ∑ j : Fin P.length, powerKernel Δ (P.get j) b * list ν z (a::P.eraseIdx j.val) N := by
  have hx (x) (hx : x ∈ a::P) := (List.nodup_append.mp hi).2.2 x hx b List.mem_cons_self
  rw [← list_pair h hu (hx _ List.mem_cons_self)]
  refine (list_edge h hi).trans_eq (Finset.sum_congr rfl fun j _ => ?_)
  rw [list_pair h hu (hx _ (List.mem_cons_of_mem _ (P.get_mem j)))]

theorem list_weighted_power (h : Input ν S z μ Δ) (hu : UnitCovariance μ Δ)
    (hi : (P ++ N).Nodup) (r s : Point 2 → ℝ) (hr : 0 ≤ r) (hs : 0 ≤ s)
    (hb : ∀ a ∈ P, ∀ b ∈ N, powerKernel Δ a b ≤ r a * s b) :
    list ν z P N ≤ (P.length.factorial : ℝ) * (P.map r).prod * (N.map s).prod := by
  refine list_weighted_bound h hi r s hr hs fun a ha b hb' => ?_
  rw [list_pair h hu ((List.nodup_append.mp hi).2.2 _ ha _ hb')]
  exact hb a ha b hb'

theorem list_row_bound (h : Input ν S z μ Δ) (hi : (P ++ N).Nodup)
    (r : Point 2 → ℝ) (hr : 0 ≤ r) (hb : ∀ a ∈ P, ∀ b ∈ N, list ν z [a] [b] ≤ r a) :
    list ν z P N ≤ (P.length.factorial : ℝ) * (P.map r).prod := by
  simpa only [List.map_const',List.prod_replicate,one_pow,mul_one] using
    list_weighted_bound h hi r (fun _ => 1) hr (fun _ => zero_le_one)
      (fun a ha b hb' => by simpa only [mul_one] using hb a ha b hb')

theorem list_bound (h : Input ν S z μ Δ) (hi : (P ++ N).Nodup) {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ a ∈ P, ∀ b ∈ N, list ν z [a] [b] ≤ C) :
    list ν z P N ≤ (P.length.factorial : ℝ) * C ^ P.length := by
  simpa only [List.map_const',List.prod_replicate] using list_row_bound h hi (fun _ => C)
    (fun _ => hC) hb

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Spot
