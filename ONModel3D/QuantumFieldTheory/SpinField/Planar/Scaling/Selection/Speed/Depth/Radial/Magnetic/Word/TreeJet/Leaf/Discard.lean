module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Leaf.Exceptional
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A clipped product agrees exactly on good records and vanishes on every discarded one. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Leaf

open Filter Finset Real WordJet PowerSeries
open scoped Classical Topology

variable {k j d : ℕ} {r C₀ δ y H : ℝ} {v : Direction}

variable (t : WordJet.Table) {B e W : ℝ}


def evaluate (f : t.Ω → t.I → Direction) :=
  ∑ x ∈ t.atoms, C (t.q x) * (t.density x * ∏ i ∈ t.legs, f x i)

def cut (k : ℕ) (r C₀ δ : ℝ) (x : t.Ω) (i : t.I) := clip k r C₀ δ (t.leg x i).f

theorem difference :
    evaluate t (fun x i => (t.leg x i).f) - evaluate t (cut t k r C₀ δ) =
      ∑ x ∈ discarded t k r C₀ δ, C (t.q x) * ∏ i ∈ t.legs.insertNone, t.source x i := by
  rw [evaluate,evaluate,← sum_sub_distrib,discarded,sum_filter]
  refine sum_congr rfl fun x _ => ?_
  rw [prod_insertNone]
  split
  · rename_i h
    obtain ⟨i,hi,hi'⟩ := h
    have hz : cut t k r C₀ δ x i = 0 := either.resolve_left hi'
    rw [prod_eq_zero hi hz,mul_zero,mul_zero,sub_zero]
    rfl
  rename_i h
  push Not at h
  have he : ∏ i ∈ t.legs, cut t k r C₀ δ x i = ∏ i ∈ t.legs, (t.leg x i).f := prod_congr rfl h
  rw [he,sub_self]

theorem trimmed (hB : 1 ≤ B) (hs : Subword t.atoms t.q t.legs (fun o i => |coeff 0 (t.leg o i).f|) B)
    (he : 0 ≤ e) (hw : 0 ≤ W) (hr : 0 ≤ r) (hu : r ≤ 1)
    (hp : ∑ x ∈ discarded t k r C₀ δ, t.q x ≤ e^4) (hm : t.moment k 1 (4*k) ≤ W^4) :
    testNorm k r (evaluate t (cut t k r C₀ δ) - evaluate t (fun x i => (t.leg x i).f)) ≤
      (k+1:ℝ) * (e * W * (2*B)^(t.legs.card+1)) := by
  rw [← neg_sub, map_neg_eq_map, difference]
  refine (map_sum_le_sum ..).trans (le_trans ?_ (tail t hB hs (filter_subset _ _) he hw hp hm))
  refine sum_le_sum fun x hx => ?_
  have h := t.q_nonneg x (mem_filter.mp hx).1
  rw [test_scale,abs_of_nonneg h]
  exact mul_le_mul_of_nonneg_left (TreeJet.norm_scale hr hu _ _) h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Leaf
end
