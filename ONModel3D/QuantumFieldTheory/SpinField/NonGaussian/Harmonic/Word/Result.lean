module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Word.Cost

/-! A cut can be chosen in physical coordinates, independently of the microscopic sites approximating a separated configuration. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Word

open Filter MeasureTheory ProbabilityTheory Threshold Dipole
open StatisticalMechanics.PhaseDiagram
open XY (evaluation)
open QFTInfra.LatticeMaximalCorrelation (IsLocalL2 Normal shift)
open scoped ComplexConjugate Topology
variable {ι κ : Type} [Fintype ι] [Fintype κ] {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {q : ι → Label} {s : κ → Label} {x : ι → Site} {y : κ → Site} {R v : ℕ}
    {n : Normal} {d : ℤ} {C t η : ℝ}

def Cut (n : Normal) (P : ι → Prop) (t u : ℝ) (x : ι → Site) :=
  (∀ i, P i → u + 4*t ≤ n.ht (x i)) ∧ (∀ i, ¬ P i → (n.ht (x i):ℝ) + 4*t ≤ u)

def shiftCost (C η t : ℝ) (q : ι → Label) (P : ι → Prop) [DecidablePred P] :=
  2 * Real.sqrt (price C η t (fun i : {j // P j} => q i) *
    price C η t (fun i : {j // ¬P j} => (q i).flip)) / t

theorem shifts_on (hν : IsFreeBoundaryState betaChi ν) {Q : ℕ → Prop} (hc : Scale.Restricted ν η C Q)
    (ht : 0 < t) (ht' : t ≤ 1) (q : ι → Label) (P : ι → Prop) [DecidablePred P] :
    ∀ᶠ v : ℕ in atTop, Q v → ∀ (n : Normal) (u : ℝ) (x : ι → Site),
      Scale.Gap x (t*(2:ℝ)^v) → Cut n P (t*(2:ℝ)^v) u x → ∀ m : ℕ,
      |kernel ν (2^v) q x - kernel ν (2^v) q (splitSites n P (-(m:ℤ)) x)| ≤
        shiftCost C η t q P * ((m:ℝ)/(2:ℝ)^v) := by
  let p := fun i : {j // P j} => q i
  let s := fun i : {j // ¬P j} => q i
  filter_upwards [ready_on hc ht ht' p,ready_on hc ht ht' (Label.flip ∘ s),
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<2)).eventually_ge_atTop (1/t)]
      with v hv hv' hm hs n u x hx hh m
  let j := ⌊t*(2:ℝ)^v⌋₊
  let d := ⌊u⌋
  have ht₀ := (div_le_iff₀' ht).mp hm
  have hj : (j:ℝ) ≤ t*2^v := Nat.floor_le (by positivity)
  have hu : t*(2:ℝ)^v ≤ 2*j+1 := by
    have h₀ : t*(2:ℝ)^v < j+1 := Nat.lt_floor_add_one _
    linarith only [h₀,Nat.cast_nonneg (α := ℝ) j]
  have hp (i : {i // P i}) : (d:ℝ)+t*2^v ≤ n.ht (x i) := by
    have hd : (d:ℝ) ≤ u := Int.floor_le u
    linarith only [hd,hh.1 i i.property,ht₀]
  have hq (i : {i // ¬P i}) : (n.ht (x i):ℝ)+2*j+t*2^v ≤ d := by
    have hd : u < d+1 := Int.lt_floor_add_one u
    linarith only [hd,hh.2 i i.property,ht₀,hj]
  rw [use_cut ν _ q P x,use_cut ν _ q P (splitSites n P _ x)]
  have he : (fun i : {i // P i} => splitSites n P (-(m:ℤ)) x i) = fun i : {i // P i} => x i := by
    funext i; exact ite_eq_left i.property
  have hf : (fun i : {i // ¬ P i} => splitSites n P (-(m:ℤ)) x i) =
      fun i : {i // ¬ P i} => (-(m:ℤ)) • n.v + x i := by
    funext i; exact ite_eq_right i.property
  rw [he,hf]
  exact (cost hν ht hu (restrict_gap hx P) (restrict_gap hx fun i => ¬P i) hp hq
    (hv hs) (hv' hs) m).trans_eq (by unfold shiftCost p s Function.comp; ring)

theorem shifts (hν : IsFreeBoundaryState betaChi ν) (hc : Scale.Control ν η C)
    (ht : 0 < t) (ht' : t ≤ 1) (q : ι → Label) (P : ι → Prop) [DecidablePred P] :
    ∀ᶠ v : ℕ in atTop, Long.Profile.Selected ν η v → ∀ (n : Normal) (u : ℝ) (x : ι → Site),
      Scale.Gap x (t*(2:ℝ)^v) → Cut n P (t*(2:ℝ)^v) u x → ∀ m : ℕ,
      |kernel ν (2^v) q x - kernel ν (2^v) q (splitSites n P (-(m:ℤ)) x)| ≤
        shiftCost C η t q P * ((m:ℝ)/(2:ℝ)^v) :=
  shifts_on hν (Q := Long.Profile.Selected ν η) hc ht ht' q P

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Word
end
