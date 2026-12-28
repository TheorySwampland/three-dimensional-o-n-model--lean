module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat.Configuration
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat.Local

/-! Distance factors of an enlarged magnetic table. The internal
weights scale exactly. Each other leg loses at most a factor of two,
without crossing the original lower cutoff. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated

open Heat Heat.Geometry Set
open QFTInfra.Foundation (Config)

variable {n : ℕ} {x : Config 2 n} {A : Finset (Fin n)} {i : Fin n}
    {d : Fin n → ℝ} {s b t c κ : ℝ}

/-- The assigned distance can lie strictly below the nearest-neighbor
distance, even before enlarging the group. -/
def factor (d : Fin n → ℝ) (A : Finset (Fin n)) (c t : ℝ) (j : Fin n) : ℝ :=
  if j ∈ A then t * d j else max c (d j / 2)

private theorem internal (h : Isolated x A s b) (hd : Component.Distances x d)
    (hs : 1 < s) (ht : t ≤ s ^ (3*b)) (hi : i ∈ A) : t * d i ≤ s ^ (-5*b) := by
  obtain ⟨j,hj,k,hk,hjk⟩ := h.pair
  have hclose : d i ≤ s ^ (-8*b) := by
    by_cases hij : i = j
    · subst j
      exact (hd.lower i k hjk).trans (h.inner i hi k hk)
    exact (hd.lower i j hij).trans (h.inner i hi j hj)
  have hp := zero_lt_one.trans hs
  refine (mul_le_mul ht hclose (hd.interval i).1.le (by positivity)).trans_eq ?_
  rw [← Real.rpow_add hp]
  ring_nf

private theorem cross (h : Isolated x A s b) (hi : i ∈ A)
    (hs : 1 < s) (hb : 0 < b) (hu : 2 ≤ s ^ b)
    (ht : t ∈ Icc (s ^ (2*b)) (s ^ (3*b))) {j k : Fin n} (hj : j ∈ A) (hk : k ∉ A) :
    s ^ (-5*b) ≤ dist (enlarge x A i t j) (enlarge x A i t k) ∧
    dist (x j) (x k) / 2 ≤ dist (enlarge x A i t j) (enlarge x A i t k) := by
  have hp := zero_lt_one.trans hs
  have hw := expanded h hi hs hb ht
  have hl : 2 * s ^ (-5*b) ≤ s ^ (-b) := by
    refine (mul_le_mul_of_nonneg_right hu (by positivity)).trans ?_
    rw [← Real.rpow_add hp]
    exact Real.rpow_le_rpow_of_exponent_le hs.le (by linarith)
  rw [hw.fixed k hk]
  have he := dist_triangle (x j) (enlarge x A i t j) (x k)
  constructor <;> linarith only [hl, h.outer j hj k hk, hw.move j hj, he]

/-- The values in the finite prefix of the recurrence still obey
the distance and cutoff conditions with the original exponent. -/
theorem distances (h : Isolated x A s b) (hi : i ∈ A)
    (hd : Component.Distances x d) (hc : ∀ j, c ≤ d j)
    (hs : 1 < s) (hb : 0 < b) (hu : 2 ≤ s ^ b)
    (ht : t ∈ Icc (s ^ (2*b)) (s ^ (3*b))) :
    Component.Distances (enlarge x A i t) (factor d A c t) ∧
      ∀ j, c ≤ factor d A c t j := by
  have ht' := (Real.one_le_rpow hs.le (show 0 ≤ 2*b by positivity)).trans ht.1
  have htp := zero_lt_one.trans_le ht'
  have hsmall := internal h hd hs ht.2 hi
  have hlow := (hc i).trans ((le_mul_of_one_le_left (hd.interval i).1.le ht').trans hsmall)
  have htop : s ^ (-5*b) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hs.le (by linarith)
  refine ⟨⟨fun j => ?_,fun j k hjk => ?_⟩,fun j => ?_⟩
  · unfold factor
    split
    · exact ⟨mul_pos htp (hd.interval j).1,(internal h hd hs ht.2 ‹_›).trans htop⟩
    exact ⟨(half_pos (hd.interval j).1).trans_le (le_max_right ..),
      max_le (hlow.trans htop) ((half_le_self (hd.interval j).1.le).trans (hd.interval j).2)⟩
  · by_cases hj : j ∈ A
    · rw [factor,ite_eq_left hj]
      by_cases hk : k ∈ A
      · rw [enlarge, enlarge, ite_eq_left hj, ite_eq_left hk, dist_add_left,
          dist_smul₀, dist_sub_right, Real.norm_of_nonneg htp.le]
        exact mul_le_mul_of_nonneg_left (hd.lower j k hjk) htp.le
      exact (internal h hd hs ht.2 hj).trans (cross h hi hs hb hu ht hj hk).1
    rw [factor,ite_eq_right hj]
    by_cases hk : k ∈ A
    · rw [dist_comm, max_le_iff]
      have he := cross h hi hs hb hu ht hk hj
      exact ⟨hlow.trans he.1,(div_le_div_of_nonneg_right
        ((hd.lower j k hjk).trans_eq (dist_comm ..)) zero_le_two).trans he.2⟩
    rw [enlarge,enlarge,ite_eq_right hj,ite_eq_right hk]
    exact (max_le (hc j) (half_le_self (hd.interval j).1.le)).trans (hd.lower j k hjk)
  · unfold factor
    split
    · exact (hc j).trans (le_mul_of_one_le_left (hd.interval j).1.le ht')
    exact le_max_left ..

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated
