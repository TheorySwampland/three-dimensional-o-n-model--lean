module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Amplitude.Bond

/-! The finite sign partition is log-supermodular in all nonnegative
endpoint lengths. In particular, the aligned amplitude weight satisfies
the lattice condition even if some radii vanish. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Amplitude

open MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open ConstructiveQFT.Model.Ising3D.ScalingLimit.FiniteSpin
open AxialComparison
open scoped unitInterval

variable {D Λ : Finset Site} {β : ℝ} {ρ c d : Site → ℝ} {u v : ↥D → I}

private theorem product_lattice (a b c d : ℝ) :
    a*b + c*d ≤ (a ⊓ c)*(b ⊓ d) + (a ⊔ c)*(b ⊔ d) := by
  rcases le_total a c with h | h <;> rcases le_total b d with k | k
  · rw [inf_eq_left.mpr h,sup_eq_right.mpr h,inf_eq_left.mpr k,sup_eq_right.mpr k]
  · rw [inf_eq_left.mpr h,sup_eq_right.mpr h,inf_eq_right.mpr k,sup_eq_left.mpr k]
    nlinarith only [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr k)]
  · rw [inf_eq_right.mpr h,sup_eq_left.mpr h,inf_eq_left.mpr k,sup_eq_right.mpr k]
    nlinarith only [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr k)]
  · rw [inf_eq_right.mpr h,sup_eq_left.mpr h,inf_eq_right.mpr k,sup_eq_left.mpr k,add_comm]

theorem mass_lattice (hb : 0 ≤ β) (Λ : Finset Site) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    mass β Λ c * mass β Λ d ≤ mass β Λ (c ⊓ d) * mass β Λ (c ⊔ d) := by
  have h := le_inf hc hd
  simp only [mass_eq]
  refine sign_partition_lattice _ (coupling_nonneg hb _ h)
    (coupling_mono hb _ h inf_le_left) (coupling_mono hb _ h inf_le_right) ?_
  intro e
  simp only [Pi.sub_apply,coupling,Pi.inf_apply,Pi.sup_apply,← mul_sub]
  apply mul_le_mul_of_nonneg_left _ hb
  linarith only [product_lattice (c e.val.1) (c (target e.val)) (d e.val.1) (d (target e.val))]

def profile (ρ c : Site → ℝ) (u : ↥D → I) (x : Site) : ℝ :=
  if hx : x ∈ D then ρ x * radius u ⟨x,hx⟩ else c x

theorem profile_in (ρ c : Site → ℝ) (u : ↥D → I) {x : Site} (hx : x ∈ D) :
    profile ρ c u x = ρ x * radius u ⟨x,hx⟩ := dite_eq_left hx

theorem profile_out (ρ c : Site → ℝ) (u : ↥D → I) {x : Site} (hx : x ∉ D) :
    profile ρ c u x = c x := dite_eq_right hx

theorem continuous_profile (ρ c : Site → ℝ) :
    Continuous (profile (D := D) ρ c) := by
  apply continuous_pi
  intro x
  by_cases hx : x ∈ D
  · simp only [profile_in ρ c _ hx]
    exact (continuous_radius _).const_mul _
  · simp only [profile_out ρ c _ hx]
    exact continuous_const

theorem profile_nonneg (hρ : 0 ≤ ρ) (hc : 0 ≤ c) (u : ↥D → I) : 0 ≤ profile ρ c u := by
  intro x
  by_cases hx : x ∈ D
  · rw [profile_in _ _ _ hx]
    exact mul_nonneg (hρ _) (radius_nonneg _ _)
  · rw [profile_out _ _ _ hx]
    exact hc _

theorem profile_mono (hρ : 0 ≤ ρ) (hc : c ≤ d) (hu : u ≤ v) :
    profile ρ c u ≤ profile ρ d v := by
  intro x
  by_cases hx : x ∈ D
  · rw [profile_in _ _ _ hx,profile_in _ _ _ hx]
    exact mul_le_mul_of_nonneg_left (radius_mono hu _) (hρ _)
  · rw [profile_out _ _ _ hx,profile_out _ _ _ hx]
    exact hc _

theorem profile_inf (hρ : 0 ≤ ρ) (c d : Site → ℝ) (u v : ↥D → I) :
    profile ρ c u ⊓ profile ρ d v = profile ρ (c ⊓ d) (u ⊓ v) := by
  funext x
  by_cases hx : x ∈ D
  · have h : Monotone fun t : I => ρ x * Real.sqrt t.val :=
      fun _ _ ht => mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ht) (hρ _)
    simp only [Pi.inf_apply,profile_in _ _ _ hx,radius]
    exact (h.map_inf _ _).symm
  · simp only [Pi.inf_apply,profile_out _ _ _ hx]

theorem profile_sup (hρ : 0 ≤ ρ) (c d : Site → ℝ) (u v : ↥D → I) :
    profile ρ c u ⊔ profile ρ d v = profile ρ (c ⊔ d) (u ⊔ v) := by
  funext x
  by_cases hx : x ∈ D
  · have h : Monotone fun t : I => ρ x * Real.sqrt t.val :=
      fun _ _ ht => mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ht) (hρ _)
    simp only [Pi.sup_apply,profile_in _ _ _ hx,radius]
    exact (h.map_sup _ _).symm
  · simp only [Pi.sup_apply,profile_out _ _ _ hx]

theorem profile_block (hb : 0 ≤ β) (D : Finset Site) (hρ : 0 ≤ ρ) (hc : 0 ≤ c) :
    BlockPartition (fun u : ↥D → I => mass β D (profile ρ c u)) := by
  refine ⟨(continuous_mass β D).comp (continuous_profile _ _),fun _ => mass_pos _ _ _,?_⟩
  intro u v
  simpa only [profile_inf hρ,profile_sup hρ,inf_idem,sup_idem] using
    mass_lattice hb D (profile_nonneg hρ hc u) (profile_nonneg hρ hc v)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Amplitude
end
