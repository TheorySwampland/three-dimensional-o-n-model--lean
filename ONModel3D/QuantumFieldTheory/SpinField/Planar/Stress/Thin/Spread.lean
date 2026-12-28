module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Thin.Displacement
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Thin.Mass
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Surface

/-! # From vanishing mass to a uniform estimate at a separated site -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.WallGate.Thin


open MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram NonGaussian

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {s q k : ℕ} {i : Site} {a C : ℝ}

/-- The lattice average over a neighborhood of radius q/k contains at
least (q/k)^3 points, including when q/k is not integral. -/
private theorem coarse_count (i : Site) (q : ℕ) (hk : 0 < k) :
    (q : ℝ)^3 ≤ (k : ℝ)^3 * (move i (box (q/k))).card := by
  rw [move,Finset.card_map,Pressure.box_card]
  have h : q ≤ k * (2*(q/k)+1) := by
    have he := Nat.mod_add_div q k
    have hu := Nat.mod_lt q hk
    rw [Nat.mul_add,Nat.mul_one]
    exact le_trans (by omega : q ≤ k * (q/k) + k)
      (Nat.add_le_add_right (Nat.mul_le_mul_left k (by omega)) _)
  exact_mod_cast (pow_le_pow_left₀ (Nat.zero_le _) h 3).trans_eq (mul_pow _ _ _)

private theorem local_sum_bound {d : Site → ℝ} (h₀ : ∀ x, 0 ≤ d x)
    (hi : ‖i‖ = (q:ℝ)) (hk : 0 < k) (ha : 0 < a) (hq : 0 < q)
    (he : ∀ w ∈ box (q/k), |d (i+w) - d i| ≤ a / (2*q))
    (hm : ∑ x ∈ box (2*q), d x ≤ a / (8 * (k:ℝ)^3) * ((2*q : ℕ) : ℝ)^2) :
    d i ≤ a / q := by
  let U := move i (box (q/k))
  have hU : U ⊆ box (2*q) := by
    intro x hx
    obtain ⟨w,hw,rfl⟩ := Finset.mem_map.mp hx
    rw [Critical.mem_box_norm]
    change ‖i+w‖ ≤ _
    have hr := (Critical.mem_box_norm.mp hw).trans (Nat.cast_le.mpr (Nat.div_le_self q k))
    push_cast
    linarith only [norm_add_le i w,hi,hr]
  have hlo : (U.card:ℝ) * (d i - a / (2*q)) ≤ ∑ x ∈ U, d x := by
    rw [← nsmul_eq_mul,← Finset.sum_const]
    refine Finset.sum_le_sum fun x hx => ?_
    obtain ⟨w,hw,rfl⟩ := Finset.mem_map.mp hx
    change _ ≤ d (i+w)
    linarith only [(abs_le.mp (he w hw)).1]

  have hu := hlo.trans ((Finset.sum_le_sum_of_subset_of_nonneg hU (fun x _ _ => h₀ x)).trans hm)
  have hc : (q:ℝ)^3 ≤ (k:ℝ)^3 * U.card := coarse_count i q hk
  have hq' : (0:ℝ) < q := Nat.cast_pos.mpr hq
  have hk' : (0:ℝ) < k := Nat.cast_pos.mpr hk
  have hcard : 0 < (U.card:ℝ) := pos_of_mul_pos_right
    (lt_of_lt_of_le (pow_pos hq' _) hc) (by positivity)
  have hb : a / (8 * (k:ℝ)^3) * ((2*q : ℕ) : ℝ)^2 ≤ U.card * (a / (2*q)) := by
    push_cast
    field_simp
    nlinarith only [hc]
  have hf := (mul_le_mul_iff_right₀ hcard).mp (hu.trans hb)
  rw [div_mul_eq_div_div_swap] at hf
  linarith only [hf]

private theorem local_error (ha : 0 < a) (hk : 20 ≤ k) (hk' : 2*C ≤ a*k)
    (hq : 0 < q) (w : Site) (hw : w ∈ box (q/k)) :
    20 * ‖w‖ ≤ q ∧ C * ‖w‖ / (q:ℝ)^2 ≤ a / (2*q) := by
  have hk₀ : (20:ℝ) ≤ k := by exact_mod_cast hk
  have hk₁ : (0:ℝ) < k := by linarith
  have hq' : (0:ℝ) < q := Nat.cast_pos.mpr hq
  have hr : (k:ℝ) * ‖w‖ ≤ q := by
    apply (mul_le_mul_of_nonneg_left (Critical.mem_box_norm.mp hw) hk₁.le).trans
    exact_mod_cast Nat.mul_div_le q k
  refine ⟨(mul_le_mul_of_nonneg_right hk₀ (norm_nonneg _)).trans hr,?_⟩
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have hw' : C * ‖w‖ * 2 ≤ a * q := by
    nlinarith only [mul_le_mul_of_nonneg_right hk' (norm_nonneg w),
      mul_le_mul_of_nonneg_left hr ha.le]
  nlinarith only [mul_le_mul_of_nonneg_right hw' hq'.le]

/-- Uniformly little-o of the inverse coarse distance, with no restriction
on the original width. -/
theorem ZeroMass.pointwise (hm : ZeroMass ν (H ν))
    (hν : IsFreeBoundaryState betaChi ν) (ht : Current.BoundedTwist) :
    ∀ a : ℝ, 0 < a → ∃ Q : ℕ, 4 ≤ Q ∧ ∀ s q : ℕ, 1 ≤ s → Q ≤ q →
      ∀ i : Site, ‖i‖ = (q:ℝ) → D ν s i ≤ a / q := by
  intro a ha
  obtain ⟨C,_,hstep⟩ := pair_displacement hν ht
  obtain ⟨k,hk⟩ := exists_nat_gt (max 20 (2*C/a))
  have hk₀ : 20 ≤ k := by exact_mod_cast (le_max_left _ _).trans hk.le
  have hk₁ : 2*C ≤ a*k := by
    rw [mul_comm a]
    exact (div_le_iff₀ ha).mp ((le_max_right _ _).trans hk.le)
  have kpos : 0 < k := by omega
  obtain ⟨Q,_,hQ⟩ := hm (a/(8*(k:ℝ)^3)) (by positivity)
  refine ⟨max Q 4,by omega,?_⟩
  intro s q hs hq i hi
  refine local_sum_bound (d := D ν s) (D_nonneg hν ht hs) hi kpos ha (by omega) ?_
    (hQ s (2*q) hs (by omega))
  intro w hw
  have he := local_error ha hk₀ hk₁ (by omega : 0 < q) w hw
  exact (hstep s q hs (by omega) i w hi.ge he.1).trans he.2

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.WallGate.Thin
end
