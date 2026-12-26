module

public import ONModel3D.StatisticalMechanics.Susceptibility.Path.Cut
public import ONModel3D.StatisticalMechanics.Susceptibility.Path.Support

/-! The normalized countable path measure. Each endpoint carries its own
field strength. The two orientations share the mass equally. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Path

open scoped ENNReal
open Weight

variable {N : ℕ+} {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  {D : ℝ} (A : Frame N V E D) (f : V → ℝ)

def coefficient (x y : V) (m : Record V E) : ℝ≥0∞ :=
  ENNReal.ofReal (f x) * (ENNReal.ofReal (f y) *
    ((tracked A x y).mass m * vacuum A f m.1))

def weight (p : Index A) : ℝ :=
  (coefficient A f p.val.1 p.val.2.1 p.val.2.2).toReal / 2

theorem weight_nonneg (p : Index A) : 0 ≤ weight A f p :=
  div_nonneg ENNReal.toReal_nonneg (by norm_num)

def total (F : V → V → Record V E → ℝ≥0∞) : ℝ≥0∞ :=
  ∑ x, ∑ y, ∑' m, coefficient A f x y m * F x y m

theorem total_eq (F : V → V → Record V E → ℝ≥0∞) :
    total A f F = ∑' p : Index A,
      coefficient A f p.val.1 p.val.2.1 p.val.2.2 * F p.val.1 p.val.2.1 p.val.2.2 := by
  let G (p : V × V × Record V E) :=
    coefficient A f p.1 p.2.1 p.2.2 * F p.1 p.2.1 p.2.2
  have hs : Function.support G ⊆ {p | Follows A p.1 p.2.1 p.2.2} := by
    intro p hp
    refine (tracked_support A p.1 p.2.1).holds (x := p.2.2) ?_
    intro hn
    exact hp (by simp [G, coefficient, hn])
  refine Eq.trans ?_ (tsum_subtype_eq_of_support_subset hs).symm
  rw [tsum_prod', tsum_fintype]
  exact Finset.sum_congr rfl fun x _ => by rw [tsum_prod', tsum_fintype]

variable {f}

theorem total_hasSum {r : ℝ} (F : V → V → Record V E → ℝ≥0∞) (h : Valued (total A f F) r) :
    HasSum (fun p : Index A => weight A f p * (F p.val.1 p.val.2.1 p.val.2.2).toReal) (r / 2) := by
  rw [total_eq] at h
  have hs := h.hasSum.div_const 2
  refine hs.congr_fun fun p => ?_
  rw [ENNReal.toReal_mul, weight, div_mul_eq_mul_div]

variable (f)

theorem total_read (F : V → V → Record V E → ℝ≥0∞) :
    total A f F = ∑ x, ENNReal.ofReal (f x) * ∑ y, ENNReal.ofReal (f y) *
      (tracked A x y).read (fun m => F x y m * vacuum A f m.1) := by
  simp only [total, Finset.mul_sum, expand, ← ENNReal.tsum_mul_left, coefficient]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    tsum_congr fun _ => by ring

theorem total_record (G : Record V E → ℝ≥0∞) :
    total A f (fun _ _ m => G m) =
      (directed A f).read (fun m => G m * vacuum A f m.1) := by
  rw [total_read]
  simp only [directed, outgoing, sum_read, scalar_mul_read]

theorem total_start (z : V) :
    total A f (fun x _ _ => if x = z then 1 else 0) =
      ENNReal.ofReal (f z) * (arm A f z).read (vacuum A f) := by
  rw [total_read, Finset.sum_eq_single z]
  · rw [← forget_outgoing, along_read, outgoing, sum_read]
    simp only [ite_true, one_mul, scalar_mul_read, forget]
    rfl
  · intro x _ hx
    simp [hx]
  · simp

theorem total_stop (z : V) :
    total A f (fun _ y _ => if y = z then 1 else 0) =
      ENNReal.ofReal (f z) * (arm A f z).read (vacuum A f) := by
  rw [total_read, ← forget_incoming, along_read, incoming, sum_read, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_eq_single z]
  · simp only [ite_true, one_mul, scalar_mul_read]
    rw [mul_left_comm]
    rfl
  · intro y _ hy
    simp [hy]
  · simp

theorem total_cut (d e : Arc E) :
    total A f (fun _ _ m => (m.2 d : ℝ≥0∞) * m.2 e) =
      (along forget (mark (multiplicity e) (mark (multiplicity d)
        (directed A f)))).read (vacuum A f) := by
  rw [total_record, along_read, mark_read, mark_read]
  simp [multiplicity, forget, mul_assoc]

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Path
end
