module

public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Projection.Envelope
public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Projection.History
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Barrier.Compact.Variable.Definition

/-! Select a record of a single observable at a power of two. The
inner radius grows with the index of the selection and can therefore
be made arbitrarily large in lattice units. The mesh denominator still
dominates every fixed multiple of this inner radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Density

open QuantumFieldTheory.SpinField Planar.Scaling.Thermal Filter
open Critical
open NonGaussian (betaChi)
open Bond (State Observable width)
open Bond.Single.Barrier.Compact.Variable (Active)
open Projection (D)

variable {ν : State} {ρ K : ℝ} {X : Observable} {n : ℕ}

def height (ν : State) (ρ : ℝ) (X : Observable) (j : ℕ) : ℝ :=
  (width 1 (2^j))^ρ * D ν X (width 1 (2^j))

private theorem width_eq (j : ℕ) : width 1 (2^j) = (2:ℝ)^j * (1/4) := by
  simp only [width,one_mul,Nat.cast_pow,Nat.cast_ofNat,mul_one_div]

private theorem interpolate (hρ : 0 ≤ ρ) {C t : ℝ}
    (hm : ∀ k ≤ n, height ν ρ X k ≤ C) (ht : 1 ≤ t) (hu : t ≤ width 1 (2^n)) :
    t ^ ρ * D ν X t ≤ (2:ℝ)^ρ * C := by
  rw [width_eq] at hu
  refine Projection.envelope_real hρ (by norm_num : (0:ℝ) < 1/4) ?_
    (le_trans (by norm_num) ht) hu
  intro j hj
  simpa only [height,width_eq] using hm j hj

theorem bound_of_height (hρ : 0 ≤ ρ) (hh : ∃ C : ℝ, ∀ k, height ν ρ X k ≤ C) :
    ∃ A : ℝ, ∀ t : ℝ, 1 ≤ t → t ^ ρ * D ν X t ≤ A := by
  obtain ⟨C,hC⟩ := hh
  refine ⟨(2:ℝ)^ρ * C,fun t ht => ?_⟩
  obtain ⟨n,hn⟩ := (((tendsto_pow_atTop_atTop_of_one_lt one_lt_two).atTop_mul_const
    (by norm_num : (0:ℝ) < 1/4)).eventually (eventually_ge_atTop t)).exists
  exact interpolate hρ (n := n) (fun j _ => hC j) ht ((width_eq n).symm ▸ hn)

private theorem record {a : ℕ → ℝ} (h : ∀ C : ℝ, ∃ k, C < a k) (L : ℕ) (B : ℝ) :
    ∃ n, L < n ∧ B < a n ∧ ∀ k ≤ n, a k ≤ a n := by
  obtain ⟨l,_,hl⟩ := Finset.exists_max_image (Finset.range (L+1)) a
    (Finset.nonempty_range_iff.mpr (by omega))
  have hh := h (max (a l) B)
  refine ⟨Nat.find hh,?_,(le_max_right _ _).trans_lt (Nat.find_spec hh),?_⟩
  · by_contra! hn
    exact (Nat.find_spec hh).not_ge
      ((hl _ (Finset.mem_range.mpr (Nat.lt_succ_of_le hn))).trans (le_max_left _ _))
  intro k hk
  rcases hk.eq_or_lt with he|hlt
  · exact he ▸ le_rfl
  exact (not_lt.mp (Nat.find_min hh hlt)).trans (Nat.find_spec hh).le

theorem active_records (hν : IsFreeBoundaryState betaChi ν) (hρ : 0 < ρ)
    (hK : 0 < K) (hX : ∀ σ, |X σ| ≤ K)
    (hl : ∀ᶠ r in atTop, DependsOn X (box r : Set Site))
    (hh : ∀ C : ℝ, ∃ k, C < height ν ρ X k) :
    ∃ j : ℕ → ℕ, Tendsto j atTop atTop ∧
      (∀ L : ℕ, ∀ᶠ i in atTop, L*(i+1) ≤ 2^(j i)) ∧
      ∀ᶠ i in atTop, Active ν ρ K ((2:ℝ)^ρ) (i+1) (2^(j i)) X := by
  choose j hj hb hm using fun i : ℕ =>
    record hh (i*(i+1)) (K*((↑(i+1 : ℕ) : ℝ)^ρ))
  refine ⟨j,tendsto_atTop_mono (fun i =>
    (Nat.le_mul_of_pos_right _ (Nat.succ_pos i)).trans (hj i).le) tendsto_id,?_,?_⟩
  · intro L
    filter_upwards [eventually_ge_atTop L] with i hi
    exact (Nat.mul_le_mul_right (i+1) hi).trans ((hj i).le.trans Nat.lt_two_pow_self.le)
  filter_upwards [(tendsto_add_atTop_nat 1).eventually hl] with i hi
  refine ⟨hi,hX,?_,?_⟩
  · rw [← Projection.D_eq_DX hν,mul_assoc]
    exact (hb i).le.trans (le_mul_of_one_le_left
      (mul_nonneg hK.le (Real.rpow_nonneg (Nat.cast_nonneg _) _ ) |>.trans (hb i).le)
      (Real.one_le_rpow one_le_two hρ.le))
  intro t ht hu
  rw [← Projection.D_eq_DX hν,← Projection.D_eq_DX hν,mul_assoc]
  exact interpolate hρ.le (hm i) ((show (1:ℝ) ≤ ↑(i+1 : ℕ) by simp).trans ht) hu

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Density
end
