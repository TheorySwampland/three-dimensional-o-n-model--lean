module

public import ONModel3D.StatisticalMechanics.Stiffness.Vanish.Block
public import ONModel3D.StatisticalMechanics.Stiffness.Vanish.Wave

/-! Local averages of a function of the momentum against the squared modulus
of a finite lattice wave packet. An average is a finite sum over the lattice
coefficients of the function. The packet has unit mass, and it is concentrated
at distance of order `1/n` from its center. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Vanish

open MeasureTheory Ward
open scoped ComplexConjugate

/-- The wave packet with amplitudes `a` centered at the momentum `k`. -/
def packet (n : ℕ) (a : Site → ℝ) (k l : Momentum) : ℂ :=
  ∑ x ∈ block n, (a x : ℂ) * wave x (l - k)

/-- The density of the packet. -/
def density (n : ℕ) (a : Site → ℝ) (k l : Momentum) : ℝ := ‖packet n a k l‖ ^ 2

variable {n : ℕ} {a : Site → ℝ} {k : Momentum} {G : Momentum → ℂ}

theorem density_nonneg (l : Momentum) : 0 ≤ density n a k l := sq_nonneg _

theorem continuous_density : Continuous (density n a k) := by
  have h (x : Site) : Continuous fun l => wave x (l - k) :=
    (continuous_wave x).comp (continuous_id.sub continuous_const)
  exact (continuous_finsetSum _ fun x _ => continuous_const.mul (h x)).norm.pow 2

theorem density_eq (l : Momentum) : (density n a k l : ℂ) = ∑ x ∈ block n, ∑ y ∈ block n,
    ((a x * a y : ℝ) : ℂ) * wave (y - x) (l - k) := by
  have h : (density n a k l : ℂ) = conj (packet n a k l) * packet n a k l := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, density]
  rw [h, packet, map_sum, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  rw [map_mul, conj_wave, Complex.conj_ofReal, sub_eq_neg_add y x, wave_add]
  push_cast
  ring

theorem integrableOn_density (hG : IntegrableOn G zone) :
    IntegrableOn (fun l => (density n a k l : ℂ) * G l) zone := by
  have hc : Continuous fun l => (density n a k l : ℂ) :=
    Complex.continuous_ofReal.comp continuous_density
  obtain ⟨C, hC⟩ := isCompact_zone.exists_bound_of_continuousOn hc.continuousOn
  exact hG.bdd_mul (c := C) hc.aestronglyMeasurable
    ((ae_restrict_mem measurableSet_zone).mono hC)

/-- The average of a function against the packet. -/
def average (n : ℕ) (a : Site → ℝ) (k : Momentum) (G : Momentum → ℂ) : ℂ :=
  (∫ l in zone, (density n a k l : ℂ) * G l) / (2 * (Real.pi : ℂ)) ^ 3

theorem average_eq (hG : IntegrableOn G zone) :
    average n a k G = ∑ x ∈ block n, ∑ y ∈ block n,
      ((a x * a y : ℝ) : ℂ) * (wave (x - y) k * coefficient G (y - x)) := by
  have hi (x y : Site) : IntegrableOn (fun l =>
      ((a x * a y : ℝ) : ℂ) * wave (x - y) k * (wave (y - x) l * G l)) zone :=
    (integrable_wave hG _).const_mul _
  have he (l : Momentum) : (density n a k l : ℂ) * G l = ∑ x ∈ block n, ∑ y ∈ block n,
      ((a x * a y : ℝ) : ℂ) * wave (x - y) k * (wave (y - x) l * G l) := by
    simp only [density_eq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    rw [wave_sub, neg_sub]
    ring
  simp only [average, he]
  rw [integral_finsetSum _ fun x _ => integrable_finsetSum _ fun y _ => hi x y, Finset.sum_div]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [integral_finsetSum _ fun y _ => hi x y, Finset.sum_div]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [integral_const_mul, coefficient]
  ring

theorem integrableOn_continuous (hG : Continuous G) : IntegrableOn G zone :=
  hG.continuousOn.integrableOn_compact isCompact_zone

theorem average_one (ha : IsWeight n a) : average n a k (fun _ => 1) = 1 := by
  rw [average_eq (integrableOn_continuous continuous_const)]
  simp only [coefficient_one, sub_eq_zero, mul_ite, mul_one, mul_zero]
  have h (x : Site) (hx : x ∈ block n) : (∑ y ∈ block n, if y = x then
      ((a x * a y : ℝ) : ℂ) * wave (x - y) k else 0) = ((a x ^ 2 : ℝ) : ℂ) := by
    rw [Finset.sum_ite_eq' _ x, ite_eq_left hx, sub_self, wave_zero, mul_one, sq]
  rw [Finset.sum_congr rfl h, ← Complex.ofReal_sum, ha.mass, Complex.ofReal_one]

theorem average_wave (ha : IsWeight n a) (i : Fin 3) :
    average n a k (fun l => wave (Pi.single i 1) (l - k)) =
      ((∑ x ∈ block n, a x * a (x + Pi.single i 1) : ℝ) : ℂ) := by
  have hc : Continuous fun l => wave (Pi.single i 1) (l - k) :=
    (continuous_wave _).comp (continuous_id.sub continuous_const)
  rw [average_eq (integrableOn_continuous hc)]
  simp only [coefficient_wave, mul_ite, mul_zero]
  rw [Finset.sum_comm, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  have h (x : Site) : y - x = -Pi.single i 1 ↔ x = y + Pi.single i 1 := by
    rw [sub_eq_iff_eq_add, neg_add_eq_sub, eq_sub_iff_add_eq, eq_comm]
  simp only [h]
  rw [Finset.sum_ite_eq' _ (y + Pi.single i 1), add_sub_cancel_left, wave_mul_neg, mul_one]
  split_ifs with hm
  · rw [mul_comm (a y)]
  · rw [ha.support _ hm, mul_zero, Complex.ofReal_zero]

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Vanish
end
