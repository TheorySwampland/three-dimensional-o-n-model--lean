module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Lattice.Filling
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Arm.Lattice

/-! Windowed readings in a finite free box. Some labels are smeared against rescaled profiles and the others stay at fixed sites. Every reading is at most its free state value, and it converges to that value as the box grows. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Lattice

open MeasureTheory Filter Set QFTInfra.Foundation Threshold
open StatisticalMechanics.PhaseDiagram.XY
open Harmonic (Label value kernel norm norm_pos)
open Harmonic.Spatial (point)
open Qualification (amplitude amplitude_pos)
open Sector (residual)
open scoped Topology
variable {κ l : Type} [Fintype κ] [Fintype l] {ν : ProbabilityMeasure (SpinConfiguration 2)}
  {Λ : Finset Site} {n L : ℕ} {p : κ → Point 2 → ℝ} {q : κ ⊕ l → Label} {M : ℝ}

/-- The unit of one smeared label: leg windows and mark windows divide by it. -/
def labelUnit (ν : ProbabilityMeasure (SpinConfiguration 2)) (n : ℕ) (a : Label) : ℝ :=
  ((2:ℝ)^n)^3 * Label.unit (Real.sqrt (axial ν (2^n))) (amplitude ν (2^n)) a

theorem labelUnit_pos (hν : IsFreeBoundaryState betaChi ν) (n : ℕ) (a : Label) : 0 < labelUnit ν n a :=
  mul_pos (by positivity) (Label.unit_pos _ (Real.sqrt_pos.mpr (Threshold.axial_pos hν _)) (amplitude_pos hν _))

theorem labelUnit_leg (ν : ProbabilityMeasure (SpinConfiguration 2)) (n : ℕ) :
    labelUnit ν n .plus = legUnit ν n ∧ labelUnit ν n .minus = legUnit ν n := ⟨rfl,rfl⟩

theorem labelUnit_mark (ν : ProbabilityMeasure (SpinConfiguration 2)) (n : ℕ) :
    labelUnit ν n .doublePlus = markUnit ν n ∧ labelUnit ν n .doubleMinus = markUnit ν n := ⟨rfl,rfl⟩

/-- A word in a finite box is a correlation of the free Gibbs measure in that box. -/
theorem word_law (q : κ → Label) (x : κ → ↥Λ) :
    residual (freeGraph betaChi_pos.le Λ) 1 (pos q x) (neg q x) =
      value (freeLaw betaChi Λ) q fun i => (x i).val := by
  classical
  rw [Sector.residual_one,freeGraph_fourier,← Arm.readCharge_moment]
  change Dipole.corr _ _ = Dipole.corr _ _
  congr 1
  rw [pos,neg,monomial_total,monomial_total,map_div,map_prod,map_prod,Harmonic.product,← Finset.prod_div_distrib]
  exact Finset.prod_congr rfl fun i _ => by
    rw [map_pow,map_pow,Arm.relabel_evaluation,atom_counts]

theorem value_limit (hν : IsFreeBoundaryState betaChi ν) (q : κ → Label) (x : κ → Site) :
    Tendsto (fun Λ => value (freeLaw betaChi Λ) q x) atTop (𝓝 (value ν q x)) := by
  have h := tendsto_freeLaw betaChi_pos.le (Ω := id) (l := atTop) (fun S => eventually_ge_atTop S)
  rw [← StatisticalMechanics.free_unique hν free_at_chi] at h
  exact ((Arm.continuous_readCharge (Harmonic.product q x)).tendsto ν).comp h

theorem norm_split (hν : IsFreeBoundaryState betaChi ν) (n : ℕ) (q : κ ⊕ l → Label) (c : κ → ℝ) (w : ℝ) :
    (∏ k, c k / labelUnit ν n (q (.inl k))) * w = norm ν (2^n) (q ∘ Sum.inr) *
      ((((2:ℝ)^n)^3)⁻¹^Fintype.card κ * ((∏ k, c k) * (w / norm ν (2^n) q))) := by
  have h₁ := norm_pos hν (2^n) (q ∘ Sum.inr)
  have h₂ : (0:ℝ) < ∏ k, Label.unit (Real.sqrt (axial ν (2^n))) (amplitude ν (2^n)) (q (.inl k)) :=
    norm_pos hν (2^n) (q ∘ Sum.inl)
  have h₃ : norm ν (2^n) q = (∏ k, Label.unit (Real.sqrt (axial ν (2^n))) (amplitude ν (2^n)) (q (.inl k))) *
      norm ν (2^n) (q ∘ Sum.inr) := by
    rw [Harmonic.norm,Harmonic.scale,Fintype.prod_sum_type]
    rfl
  rw [h₃,Finset.prod_div_distrib]
  simp only [labelUnit]
  rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,inv_pow]
  field_simp

variable [DecidableEq κ]

/-- A word in a box with some labels smeared in the rescaled windows. -/
def reading (Λ : Finset Site) (ν : ProbabilityMeasure (SpinConfiguration 2)) (n : ℕ)
    (p : κ → Point 2 → ℝ) (q : κ ⊕ l → Label) (z : l → ↥Λ) : ℝ :=
  ∑ x : κ → ↥Λ, (∏ k, p k (point n (x k).val) / labelUnit ν n (q (.inl k))) *
    residual (freeGraph betaChi_pos.le Λ) 1 (pos q (Sum.elim x z)) (neg q (Sum.elim x z))

/-- Outside a fixed box the smeared labels carry no weight. -/
theorem weight_zero (hp : ∀ k, Bump (p k) M L) {x : κ → Site}
    (hx : x ∉ Fintype.piFinset fun _ : κ => box (L*2^n)) : ∏ k, p k (point n (x k)) = 0 := by
  rw [Fintype.mem_piFinset,not_forall] at hx
  obtain ⟨k,hk⟩ := hx
  exact Finset.prod_eq_zero (Finset.mem_univ k) (by_contra fun h0 => hk ((hp k).lattice h0))

theorem smear_sum (hp : ∀ k, Bump (p k) M L) (z : l → Site) :
    smear ν n p q z = (((2:ℝ)^n)^3)⁻¹^Fintype.card κ *
      ∑ x ∈ Fintype.piFinset fun _ : κ => box (L*2^n), integrand ν n p q z x := by
  rw [smear,tsum_eq_sum fun x hx => by rw [integrand,weight_zero hp hx,zero_mul]]

theorem reading_law (hν : IsFreeBoundaryState betaChi ν) (z : l → ↥Λ) :
    reading Λ ν n p q z = norm ν (2^n) (q ∘ Sum.inr) * ((((2:ℝ)^n)^3)⁻¹^Fintype.card κ *
      ∑ x : κ → ↥Λ, (∏ k, p k (point n (x k).val)) *
        (value (freeLaw betaChi Λ) q (Sum.elim (fun k => (x k).val) fun i => (z i).val) / norm ν (2^n) q)) := by
  rw [reading,Finset.mul_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [word_law,norm_split hν]
  have he : (fun i => (Sum.elim x z i).val) = Sum.elim (fun k => (x k).val) fun i => (z i).val := by
    funext i
    cases i <;> rfl
  rw [he]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Lattice
end
