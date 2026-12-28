module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Report.Layer.Increment
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Report.Layer.Geometry.Strip

/-!
# Conditional entropy along an oriented strip

Translation identifies all tails of the same length. Nested
conditional laws then give increasing first differences. We
compare a short difference with a block of one third the scale.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Displacement.Report.Layer

open Critical NonGaussian MeasureTheory Filter StatisticalMechanics
open StatisticalMechanics.LayerBridge.Exterior (read information)
open scoped ENNReal Topology


/-- Information between the two ends of a strip conditioned on
its exterior. The omitted middle layers have width ⌊r/3⌋. -/
def StripBudget (ν : ProbabilityMeasure (SpinConfiguration 2)) : Prop :=
  ∃ A : ℝ, 0 < A ∧ ∀ᶠ r : ℕ in atTop, ∀ (d : Strip r) (T : ℕ), 3*r ≤ T → T ≤ 6*r →
    let L := r / 3
    price ν (d.D L) (d.D (L+L)) (d.D (L+T)) ≤ A

namespace Strip

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {r : ℕ} (d : Strip r)

theorem tail (hν : IsFreeBoundaryState betaChi ν) (a n : ℕ) :
    E ν (d.D (a+n) \ d.D a) = E ν (d.D n) := by
  obtain ⟨v, hv⟩ := d.slide a n
  rw [hv, E_move hν]

theorem slope (hν : IsFreeBoundaryState betaChi ν) :
    Monotone (fun n => E ν (d.D (n+1)) - E ν (d.D n)) := by
  intro i j hij
  have h := increment_mono hν (d.mono (show 1 ≤ 1+i by omega))
    (d.mono (Nat.add_le_add_left hij 1))
  rw [d.tail hν, d.tail hν, Nat.add_comm 1 i, Nat.add_comm 1 j] at h
  exact h

theorem price_formula (hν : IsFreeBoundaryState betaChi ν) (L : ℕ) {T : ℕ} (h : L ≤ T) :
    price ν (d.D L) (d.D (L+L)) (d.D (L+T)) =
      (E ν (d.D (L+T)) - E ν (d.D T)) - (E ν (d.D (L+L)) - E ν (d.D L)) := by
  rw [price_eq hν (d.mono (Nat.le_add_right L L)) (d.mono (Nat.add_le_add_left h L)),
    d.tail hν, d.tail hν]

private theorem sandwich (f : ℕ → ℝ) (h : Monotone (fun n => f (n+1) - f n))
    (a n : ℕ) :
    (n : ℝ) * (f (a+1) - f a) ≤ f (n+a) - f a ∧
      f (n+a) - f a ≤ (n : ℝ) * (f (n+a+1) - f (n+a)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hd := h (show a ≤ n+a by omega)
    have hu := h (show n+a ≤ n+a+1 by omega)
    have hm := mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg n)
    rw [Nat.succ_add, Nat.cast_succ]
    constructor
    · linarith only [ih.1, hd]
    · linarith only [ih.2, hu, hm]

/-- The cost for a prefix of k layers is paid for by a fraction
of the conditional information between two separated end blocks. -/
theorem short (hν : IsFreeBoundaryState betaChi ν) {k N : ℕ}
    (hk : 1 ≤ k) (hr : 8*k ≤ r) (hN : 3*r ≤ N) :
    let L := r / 3
    (E ν (d.D (k+N)) - E ν (d.D N)) - (E ν (d.D r) - E ν (d.D (r-k))) ≤
      4 * price ν (d.D L) (d.D (L+L)) (d.D (L+(k+N))) * k / r := by
  intro L
  let f := fun n => E ν (d.D n)
  let g := fun n => f (n+1) - f n
  have h : Monotone g := d.slope hν
  let δ := g (k+N) - g (L+L)
  have hL : L + L ≤ r-k := by unfold L; omega
  have hδ : 0 ≤ δ := sub_nonneg.mpr (h (by omega))
  have hh : (k : ℝ) * g (L+L) ≤ f r - f (r-k) := by
    have hl := (sandwich f h (r-k) k).1
    rw [show k + (r-k) = r by omega] at hl
    exact (mul_le_mul_of_nonneg_left (h hL) (Nat.cast_nonneg k)).trans hl
  have hs : (f (k+N) - f N) - (f r - f (r-k)) ≤ (k : ℝ) * δ := by
    rw [show δ = g (k+N) - g (L+L) by rfl, mul_sub]
    exact sub_le_sub (sandwich f h N k).2 hh
  have hp : (L : ℝ) * δ ≤ price ν (d.D L) (d.D (L+L)) (d.D (L+(k+N))) := by
    rw [d.price_formula hν L (by omega), show δ = g (k+N) - g (L+L) by rfl, mul_sub]
    exact sub_le_sub (sandwich f h (k+N) L).1 (sandwich f h L L).2
  have hl : (r : ℝ) ≤ 4 * L := by
    exact_mod_cast (show r ≤ 4 * L by unfold L; omega)
  have hv : (r : ℝ) * δ ≤ 4 * price ν (d.D L) (d.D (L+L)) (d.D (L+(k+N))) := by
    linarith only [mul_le_mul_of_nonneg_right hl hδ, hp]
  have hpos : 0 < (r : ℝ) := by exact_mod_cast (show 0 < r by omega)
  refine hs.trans ((le_div_iff₀ hpos).mpr ?_)
  rw [show (k : ℝ) * δ * r = (r : ℝ) * δ * k by ring]
  exact mul_le_mul_of_nonneg_right hv (Nat.cast_nonneg k)

end Strip

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Displacement.Report.Layer
end
