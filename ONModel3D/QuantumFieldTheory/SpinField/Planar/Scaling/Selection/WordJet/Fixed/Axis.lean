module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet.Endpoint

/-! For a stationary second point only one univariate graded density
is needed. The path below constructs the second point as the constant
one in every local row, including records of zero mass. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet.Fixed

open PowerSeries Finset Filter Real
open Meet.Sparse

/-- Insert the displacement scale and retain a constant test direction. -/
def embed (a : ℝ) : Direction →+* Shift :=
  (PowerSeries.map C).comp (rescale a)

def evaluate (a : ℝ) (m : ℕ) (f : Direction) : ℝ :=
  ∑ i ∈ range (m+1), a^i * coeff i f

theorem coeff_embed (a : ℝ) (i : ℕ) (f : Direction) :
    coeff i (embed a f) = C (a^i * coeff i f) := by
  rw [embed, RingHom.comp_apply, coeff_map, coeff_rescale]

theorem read_embed (a : ℝ) (m : ℕ) (f : Direction) :
    read m (embed a f) = C (evaluate a m f) := by
  simp only [read, coeff_embed, evaluate, map_sum]

theorem radius_embed {a : ℝ} (ha : 0 < a) (k m : ℕ) (f : Direction) :
    radius (testNorm k a) m a⁻¹ (embed a f) = radius realNorm m 1 f := by
  rw [radius_eq, radius_eq realNorm m 1]
  simp only [coeff_embed, testNorm, radius_C, abs_one, one_pow, realNorm_eq, abs_mul,
    abs_pow, abs_inv, mul_one]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_right_comm, inv_pow, mul_inv_cancel₀ (pow_pos (abs_pos.mpr ha.ne') i).ne', one_mul]

/-- Only the actual side has positive degrees. The full-prefix
density and its two local counterparts refer to the same history. -/
structure Axis (H : History) where
  full : H.law.Ω → ℕ → Direction
  added : ∀ i, (H.step i).joint.data.Ω → Direction
  near : ∀ i, (H.step i).prior.data.Ω → Direction
  start : ∀ x ∈ H.law.atoms, full x 0 = 1

variable {H : History}

namespace Axis

variable (v : Axis H)

def rows (x : H.law.Ω) : Thread.Chain Direction where
  full := v.full x
  added i := v.added i ((H.step i).joint.read x)
  near i := v.near i ((H.step i).prior.read x)

def path (a : ℝ) : Thread.Path H where
  first x i := embed a (v.full x i)
  second _ _ := 1
  joint i := ⟨fun y => embed a (v.added i y), fun _ => 1⟩
  prior i := ⟨fun y => embed a (v.near i y), fun _ => 1⟩
  first_zero x hx := by rw [v.start _ hx, map_one]
  second_zero _ _ := rfl

theorem normalized {x : H.law.Ω} {a : ℝ} (h : (v.rows x).Normalized H.length) :
    ((v.path a).source x).Normalized H.length ∧ ((v.path a).target x).Normalized H.length := by
  constructor
  · intro i hi
    change coeff 0 (embed a ((v.rows x).added i)) = 1 ∧
      coeff 0 (embed a ((v.rows x).near i)) = 1
    simp only [coeff_embed, (h i hi).1, (h i hi).2, pow_zero, mul_one, map_one, and_self]
  · intro i _
    change coeff 0 (1:Direction) = 1 ∧ coeff 0 (1:Direction) = 1
    simp

theorem defect (a : ℝ) (x : H.law.Ω) (i : ℕ) :
    ((v.path a).source x).defect i = embed a ((v.rows x).defect i) := by
  simp only [Thread.Chain.defect, map_sub, map_mul]
  rfl

theorem row {a : ℝ} (ha : 0 < a) (x : H.law.Ω) (k m : ℕ) (i : Option ℕ) :
    ((v.path a).source x).row (testNorm k a) m a⁻¹ i =
      (v.rows x).row realNorm m 1 i := by
  cases i with
  | none =>
    change 1 + radius (testNorm k a) m a⁻¹ (embed a (v.full x 0)) = _
    rw [radius_embed ha]
    rfl
  | some i =>
    simp only [Thread.Chain.row, defect, radius_embed ha]
    simp only [Thread.Path.source, path, rows, radius_embed ha]

theorem target_row (a : ℝ) (x : H.law.Ω) (k : ℕ) (i : Option ℕ) :
    ((v.path a).target x).row realNorm k 1 i = 2 := by
  cases i <;> norm_num [Thread.Chain.row, Thread.Chain.defect, Thread.Path.target, path]

theorem evaluation_eq (a : ℝ) (m : ℕ) (x : H.law.Ω) :
    evaluation (v.path a) m x = evaluate a m (v.full x H.length) := by
  simp only [evaluation, path, read_embed, coeff_zero_eq_constantCoeff_apply, constantCoeff_C]

end Axis
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet.Fixed
