module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Expansion.Onto

/-! A norm lower bound at a single radius controls inverse flow at
all smaller scales. Its sharp exponent places the entire subspace in
the backward-orbit band. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Expansion

open Critical QFTInfra.Foundation QFTInfra.CFT
open Filter Insertion.Radial
open scoped Topology RealInnerProductSpace NNReal

variable {G : ScalarStressKernel 2 (Fin 2)} {Δ t s p : ℝ}
    {E : Submodule ℝ (Space G Δ)} {x : Space G Δ}

theorem unit_pow (ht : UnitRadius t) (n : ℕ) : UnitRadius (t ^ n) :=
  ⟨pow_pos ht.1 n, pow_le_one₀ ht.1.le ht.2⟩

theorem norm_mono (hc : G.IsConformal (fun _ => Δ)) (hb : BoundedOrbit G Δ)
    (hs : UnitRadius s) (ht : UnitRadius t) (hst : s ≤ t) (x : Space G Δ) :
    ‖flow G Δ s x‖ ≤ ‖flow G Δ t x‖ := by
  have hq : UnitRadius (s / t) := ⟨div_pos hs.1 ht.1, (div_le_one ht.1).mpr hst⟩
  have h := flow_contract hc hb hq (flow G Δ t x)
  rw [flow_mul hc hb hq ht, div_mul_cancel₀ _ ht.1.ne'] at h
  exact h

theorem power_lower (hc : G.IsConformal (fun _ => Δ)) (hb : BoundedOrbit G Δ)
    (ht : UnitRadius t) (hi : ∀ x ∈ E, flow G Δ t x ∈ E)
    (hl : ∀ x ∈ E, t ^ p * ‖x‖ ≤ ‖flow G Δ t x‖)
    (n : ℕ) (x : Space G Δ) (hx : x ∈ E) :
    (t ^ n) ^ p * ‖x‖ ≤ ‖flow G Δ (t ^ n) x‖ := by
  induction n generalizing x with
  | zero => simp [flow_one hc hb]
  | succ n ih =>
    rw [pow_succ, Real.mul_rpow (unit_pow ht n).1.le ht.1.le, mul_assoc,
      ← flow_mul hc hb (unit_pow ht n) ht]
    exact (mul_le_mul_of_nonneg_left (hl _ hx) (Real.rpow_nonneg (unit_pow ht n).1.le p)).trans
      (ih _ (hi _ hx))

theorem all_lower (hc : G.IsConformal (fun _ => Δ)) (hb : BoundedOrbit G Δ)
    (ht : UnitRadius t) (ht' : t < 1) (hp : 0 ≤ p)
    (hi : ∀ x ∈ E, flow G Δ t x ∈ E)
    (hl : ∀ x ∈ E, t ^ p * ‖x‖ ≤ ‖flow G Δ t x‖)
    (hs : UnitRadius s) (x : Space G Δ) (hx : x ∈ E) :
    (t * s) ^ p * ‖x‖ ≤ ‖flow G Δ s x‖ := by
  obtain ⟨n, hn, hn'⟩ := exists_nat_pow_near_of_lt_one hs.1 hs.2 ht.1 ht'
  have hr : t * s ≤ t ^ (n + 1) := by
    rw [pow_succ', mul_comm t s, mul_comm t (t ^ n)]
    exact mul_le_mul_of_nonneg_right hn' ht.1.le
  exact (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (ht.mul hs).1.le hr hp)
    (norm_nonneg x)).trans ((power_lower hc hb ht hi hl (n+1) x hx).trans
      (norm_mono hc hb (unit_pow ht _) hs hn.le x))

theorem into_band (hc : G.IsConformal (fun _ => Δ)) (hb : BoundedOrbit G Δ)
    (he : IsClosed (E : Set (Space G Δ))) (hi : ∀ s, UnitRadius s →
      ∀ x ∈ E, flow G Δ s x ∈ E)
    (ht : UnitRadius t) (ht' : t < 1) (hp : 0 ≤ p)
    (hl : ∀ x ∈ E, t ^ p * ‖x‖ ≤ ‖flow G Δ t x‖) :
    E ≤ Band G Δ p := by
  intro v hv
  have hw := fun {s : ℝ} (hs : UnitRadius s) =>
    all_lower hc hb ht ht' hp (hi _ ht) hl hs
  have hpos := fun {s : ℝ} (hs : UnitRadius s) => Real.rpow_pos_of_pos (ht.mul hs).1 p
  have hex (s : ℝ) : ∃ y ∈ E, UnitRadius s → flow G Δ s y = v := by
    by_cases hs : UnitRadius s
    · obtain ⟨y, hy, hy'⟩ := onto _ (flow_symm hc hb hs) he (hi _ hs) (hpos hs) (hw hs) hv
      exact ⟨y, hy, fun _ => hy'⟩
    · exact ⟨0, E.zero_mem, fun h => (hs h).elim⟩
  choose u hu hu' using hex
  refine ⟨u, ⟨?_, ‖v‖ / t ^ p, ?_⟩, ?_⟩
  · intro s r hs hr
    apply one_to_one (flow G Δ r) (hpos hr) (hw hr) (hi s hs _ (hu _)) (hu _)
    rw [flow_mul hc hb hr hs, mul_comm r s, hu' _ (hs.mul hr), hu' _ hr]
  · intro s hs
    have hk := hw hs _ (hu s)
    rw [hu' _ hs] at hk
    rw [Real.rpow_neg hs.1.le, ← div_eq_mul_inv, ← div_mul_eq_div_div,
      ← Real.mul_rpow ht.1.le hs.1.le]
    exact (le_div_iff₀ (hpos hs)).mpr (by rw [mul_comm]; exact hk)
  · simpa only [flow_one hc hb] using hu' _ unit_one

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Expansion
end
