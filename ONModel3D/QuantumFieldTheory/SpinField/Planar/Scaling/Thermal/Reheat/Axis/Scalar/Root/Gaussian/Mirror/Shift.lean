module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Mirror.Gradient.Total
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Mirror.Even
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Update.First
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Mass.Axis

/-! Displaced increments in the thermal mirror seminorm. The first
moments of the array keep their inversion parity, so a gain of more
than two powers for odd readings gives more than three powers for
the whole displacement. The undisplaced sum is left explicit. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Mirror

open Critical MeasureTheory StatisticalMechanics.PhaseDiagram
open Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Mesh
open Stress.Fixed.Construction.Mesh.Root
open Contact (ScalarTest)
open Displacement (InBox step remainder rate_pos cost first_support)
open Shell (mirror mirror_nonneg)
open QFTInfra.LatticeMaximalCorrelation (incr)

local notation "Ω" => SpinConfiguration 2

variable (b : Length.Band) {r s : ℕ}

theorem shiftSum_le {W : Site → Observable}
    (hW : ∀ u ∈ box r, InBox (XY.freeState b) r (W u)) (hr : 0 < r) (hs : 8*r ≤ s) :
    mirror (XY.freeState b) (shiftSum r W) s ≤ mirror (XY.freeState b) (total r W) s +
      cost / s * (∑ i : Fin 3, mirror (XY.freeState b) (first r W i) (s/2)) +
      cost * ((r:ℝ) / s)^2 * ∑ u ∈ box r, mirror (XY.freeState b) (W u) (s/2) := by
  refine (decompose_le b hW hr (by omega : r+r ≤ s)).trans ?_
  rw [Finset.mul_sum,Finset.mul_sum]
  exact add_le_add (add_le_add le_rfl (Finset.sum_le_sum fun i _ =>
    first_le b (first_support hW i) hr hs i))
    (Finset.sum_le_sum fun u hu => error_le b (hW u hu) hr hs hu)

/-- Strictly more than two powers for the invariant readings which are
odd under inversion. Any fixed small part θ of the correlation length
and any fixed initial radius R are allowed. The moment is the common
bound for the reference laws. -/
def OddGain (R k : ℕ) (θ ε C : ℝ) : Prop :=
  ∀ (b : Length.Band) (r s : ℕ) (X : Ω → ℝ) (M : ℝ), 1 ≤ r → R ≤ r → k*r ≤ s →
    (s:ℝ) * m b ≤ θ →
    ScalarTest (box r) X → (∀ σ, X (σ ∘ Neg.neg) = -X σ) →
    (∀ μ, Gaussian.Update.Input b r μ → lpNorm X 6 μ.toMeasure ≤ M) →
    mirror (XY.freeState b) X s ≤ C * ((r:ℝ)/s)^(2+ε) * M

theorem half_radius (hs : 2 ≤ s) : (r:ℝ) / ((s/2 : ℕ) : ℝ) ≤ 3 * ((r:ℝ)/s) := by
  have h₀ : 0 < (s:ℝ) := Nat.cast_pos.mpr (by omega)
  have h₁ : 0 < ((s/2 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hu : (s:ℝ) ≤ 3 * ((s/2 : ℕ) : ℝ) := by exact_mod_cast (show s ≤ 3*(s/2) by omega)
  rw [← mul_div_assoc,div_le_div_iff₀ h₁ h₀]
  linarith only [mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg r : (0:ℝ) ≤ r)]

private theorem first_part {R k : ℕ} {θ ε C L : ℝ} (ho : OddGain R k θ ε C) (hε : 0 < ε) (hC : 0 ≤ C)
    {V : Site → Observable} (hv : Gaussian.Update.ArrayBound b r V 6 L) (hL : 0 ≤ L)
    (hr : 1 ≤ r) (hR : R ≤ r) (hs : 2 ≤ s) (hk : k*r ≤ s/2) (hm : ((s/2 : ℕ):ℝ) * m b ≤ θ) :
    cost / s * (∑ i : Fin 3, mirror (XY.freeState b) (first r V i) (s/2)) ≤
      3 * cost * C * 3^(2+ε) * L * ((r:ℝ)/s)^(3+ε) := by
  have h₀ : 0 < (s:ℝ) := Nat.cast_pos.mpr (by omega)
  have hr' : 0 < (r:ℝ) := Nat.cast_pos.mpr hr
  have hc : 0 < cost := Displacement.cost_pos
  have hx : 0 < (r:ℝ)/s := by positivity
  have hh := Real.rpow_le_rpow (by positivity) (half_radius (r := r) hs)
    (by positivity : 0 ≤ 2+ε)
  rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 3) hx.le] at hh
  have hi (i : Fin 3) : mirror (XY.freeState b) (first r V i) (s/2) ≤
      C * (3^(2+ε) * ((r:ℝ)/s)^(2+ε)) * (r*L) :=
    (ho b r (s/2) _ _ hr hR hk hm (hv.first_test i) (hv.first_odd i)
      (fun μ hμ => hv.first_bound hμ i)).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hh hC) (by positivity))
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => hi i) (by positivity)).trans_eq ?_
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    show 3+ε = 1+(2+ε) by ring,Real.rpow_add hx 1,Real.rpow_one]
  push_cast
  field_simp

private theorem second_part {δ K A : ℝ} (h : Contact.Neutral.Decay δ K) (hd : 0 ≤ δ)
    (hK : 0 ≤ K) {V : Site → Observable} {p : ℕ} {L : ℝ}
    (hv : Gaussian.Update.ArrayBound b r V p L)
    (ha : ∑ u ∈ box r, lpNorm (V u) 4 (XY.freeState b).toMeasure ≤ A)
    (hA : 0 ≤ A) (hr : 1 ≤ r) (hs : 8*r ≤ s) :
    cost * ((r:ℝ) / s)^2 * (∑ u ∈ box r, mirror (XY.freeState b) (V u) (s/2)) ≤
      cost * K * 2^δ * 3^δ * A * ((r:ℝ)/s)^(2+δ) := by
  have h₀ : 0 < (s:ℝ) := Nat.cast_pos.mpr (by omega)
  have hr' : 0 < (r:ℝ) := Nat.cast_pos.mpr hr
  have hc : 0 < cost := Displacement.cost_pos
  have hx : 0 < (r:ℝ)/s := by positivity
  have hh := Real.rpow_le_rpow (by positivity) (half_radius (r := r) (by omega : 2 ≤ s)) hd
  rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 3) hx.le] at hh
  have he := (even_sum h hd hK hr (by omega : r < s/2) hv ha).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hh (by positivity)) hA)
  refine (mul_le_mul_of_nonneg_left he (by positivity)).trans_eq ?_
  rw [Real.rpow_add hx,show ((r:ℝ)/s)^(2:ℝ) = ((r:ℝ)/s)^2 by norm_cast]
  ring

/-- Both displaced terms of the change of net. Neither the depth nor
the number of cells enters the exponent. -/
theorem displaced (d : Design) {R k : ℕ} {θ ε C : ℝ} (ho : OddGain R k θ ε C) (hε : 0 < ε) (hC : 0 ≤ C) :
    ∃ γ H : ℝ, 0 < γ ∧ γ ≤ ε ∧ 0 < H ∧ ∀ {a : Spacing} {j : ℕ} {N : Nets}, d.Pair a j N →
      ∀ (b : Length.Band) (c : Part) (s : ℕ), R ≤ 2*N.reach → 8*(2*N.reach) ≤ s →
        k*(2*N.reach) ≤ s/2 → (s:ℝ) * m b ≤ θ →
        mirror (XY.freeState b) (shiftSum (2*N.reach) (d.increment N b c)) s ≤
          mirror (XY.freeState b) (total (2*N.reach) (d.increment N b c)) s +
            H * ((Design.span a (j+1))⁻¹ ^ 3 * d.trim (j+1)^27) *
              ((↑(2*N.reach : ℕ) : ℝ) / s) ^ (3+γ) := by
  obtain ⟨δ,K,hδ,_,hK,h⟩ := Contact.Neutral.decay
  have hc : 0 < cost := Displacement.cost_pos
  have hd := zero_le_one.trans hδ.le
  have hK' := zero_lt_one.trans_le hK
  have h₄ := d.arrayCost_pos 4
  have h₆ := d.arrayCost_pos 6
  let A := 3 * cost * C * 3^(2+ε) * d.arrayCost 6
  let B := cost * K * 2^δ * 3^δ * d.arrayCost 4
  refine ⟨min ε (δ-1),A+B,lt_min hε (sub_pos.mpr hδ),min_le_left _ _,
    by unfold A B; positivity,?_⟩
  intro a j N hp b c s hR hs hk hm
  let r := 2*N.reach
  let L := (Design.span a (j+1))⁻¹ ^ 3 * d.trim (j+1)^27
  have hspan := Design.span_pos a (j+1)
  have ht := zero_lt_one.trans_le (d.trim_one (j+1))
  have hL : 0 < L := by unfold L; positivity
  have hr : 1 ≤ r := by have := hp.reach_pos; unfold r; omega
  have hs₀ : 0 < (s:ℝ) := Nat.cast_pos.mpr (by omega)
  have hr₀ : 0 < (r:ℝ) := Nat.cast_pos.mpr hr
  have hx : 0 < (r:ℝ)/s := by positivity
  have hx' : (r:ℝ)/s ≤ 1 := (div_le_one hs₀).mpr (Nat.cast_le.mpr (by omega))
  have hv := hp.increment_bound b c (by decide : 1 ≤ 6)
  have hm' : ((s/2 : ℕ):ℝ) * m b ≤ θ :=
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.div_le_self s 2))
      (m_nonneg (Length.in_band b.property))).trans hm
  have h₁ := first_part b ho hε hC hv (by positivity) hr hR (by omega) hk hm'
  have h₂ := second_part b h hd hK'.le hv (hp.sum_cost b c (Or.inl rfl))
    (by positivity) hr hs
  have hW (u : Site) (hu : u ∈ box r) : InBox (XY.freeState b) r (d.increment N b c u) :=
    inBox b (hv.localize u hu).continuous (hv.localize u hu).support
  have hsum := shiftSum_le b hW hr hs
  have hu₁ := Real.rpow_le_rpow_of_exponent_ge hx hx'
    (show 3 + min ε (δ-1) ≤ 3+ε from add_le_add_right (min_le_left _ _) _)
  have hu₂ := Real.rpow_le_rpow_of_exponent_ge hx hx'
    (show 3 + min ε (δ-1) ≤ 2+δ by linarith only [min_le_right ε (δ-1)])
  have hA : 0 ≤ A*L := by unfold A; positivity
  have hB : 0 ≤ B*L := by unfold B; positivity
  have h₁' := h₁.trans_eq (show _ = A*L * ((r:ℝ)/s)^(3+ε) by unfold A L; ring)
  have h₂' := h₂.trans_eq (show _ = B*L * ((r:ℝ)/s)^(2+δ) by unfold B L; ring)
  have h₃ := h₁'.trans (mul_le_mul_of_nonneg_left hu₁ hA)
  have h₅ := h₂'.trans (mul_le_mul_of_nonneg_left hu₂ hB)
  change _ ≤ _ + (A+B) * L * ((r:ℝ)/s)^(3 + min ε (δ-1))
  linarith only [hsum,h₃,h₅]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Mirror
