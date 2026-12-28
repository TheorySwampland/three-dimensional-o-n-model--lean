module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Heat
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Cumulant.Vacuum

/-! Restrict the vacuum subtraction to the actual bonds of the weakened
ring. The same mask acts on every label, including labels assigned to
a vacuum block. Repeated bonds are retained as distinct slots. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Slot

open MeasureTheory PowerSeries StatisticalMechanics StatisticalMechanics.PhaseDiagram
open NonGaussian (betaChi)
open Thermal.Dose.Forest (Vacuum word mass domain positions select thermal)
open Thermal.Dose.Cumulant (corrected continuous_corrected)
open XY.Current (mem_internal)

variable {B K n k : ℕ} {T : ℕ → ℝ}

def mark (B K n : ℕ) (e : LatticeBond) : ℝ := if e ∈ bonds B K n then 1 else 0

def mask (B K n : ℕ) (x : Fin k → LatticeBond) : ℝ := ∏ j, mark B K n (x j)

def counter (B K : ℕ) (T : ℕ → ℝ) (n J : ℕ) : Vacuum := fun k x =>
  mask B K n x * Thermal.Dose.Cumulant.vacuum (XY.freeState betaChi) T 1 n J k x

def multiplier (B K : ℕ) (T : ℕ → ℝ) (n J : ℕ) : PowerSeries ℝ :=
  Thermal.Dose.Forest.series 1 n (counter B K T n J)

theorem constant (B K : ℕ) (T : ℕ → ℝ) (n J : ℕ) :
    constantCoeff (multiplier B K T n J) = 1 := by
  apply Thermal.Dose.Forest.constant_series
  intro x
  simp [counter, mask, Thermal.Dose.Cumulant.vacuum_empty]

theorem mark_word (B K : ℕ) (T : ℕ → ℝ) (n J : ℕ) (x : Fin k → LatticeBond)
    (σ : SpinConfiguration 2) :
    word (counter B K T n J)
      (fun e => mark B K n e * thermal (XY.freeState betaChi) T 1 n e σ) k x =
        mask B K n x * corrected (XY.freeState betaChi) T 1 n J x Finset.univ σ := by
  rw [← Thermal.Dose.Cumulant.word_corrected, word, word, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  have he : mask B K n (select s x) = ∏ i ∈ s, mark B K n (x i) :=
    (s.equivFin.symm.prod_comp (fun i : ↥s => mark B K n (x i.val))).trans
      (Finset.prod_coe_sort s (fun i => mark B K n (x i)))
  rw [counter, he, Finset.prod_mul_distrib, mask, ← Finset.prod_mul_prod_compl s]
  ring

theorem inside (hn : Ring.Fits B K n) {e : LatticeBond} (he : e ∈ bonds B K n) :
    e.1 ∈ box n := by
  have hi := Ring.Lattice.band_subset K _ (mem_internal.mp he).1
  refine Critical.Cut.box_subset ?_ hi
  have h : (K : ℝ) * Ring.radius B K n ≤ n :=
    hn.outside.le.trans (half_le_self (Nat.cast_nonneg n))
  exact_mod_cast h

theorem sum_mark (hn : Ring.Fits B K n) (T : ℕ → ℝ) (σ : SpinConfiguration 2) :
    (∑ e ∈ domain 1 n, mark B K n e * thermal (XY.freeState betaChi) T 1 n e σ) /
      (n : ℝ)^3 = heat B K T n σ := by
  have hs : bonds B K n ⊆ domain 1 n := by
    intro e he
    exact Finset.mem_product.mpr ⟨Critical.Cut.box_subset (by omega) (inside hn he),
      Finset.mem_univ _⟩
  have he (e : LatticeBond) (he : e ∈ bonds B K n) :
      e ∈ incidentBonds (box n) := by
    exact mem_incident.mpr (.inl (inside hn he))
  have hpos : 0 < n := lt_of_lt_of_le (by decide) hn.outer_steps
  rw [← Finset.sum_subset hs (fun e _ h => by simp [mark,h]), heat]
  simp only [mark, thermal, ite_mul, one_mul, zero_mul, Finset.sum_ite_of_true (fun _ h => h),
    Finset.sum_ite_of_true he, ← Finset.mul_sum, ← Finset.sum_div, Finset.sum_sub_distrib,
    Pressure.readings_energy, Pressure.energy_apply]
  rw [mul_div_cancel_left₀ _ (by positivity)]

/-- Critical kernel with one nonnegative source, or the vacuum kernel
when the source is one. -/
def kernel (B K : ℕ) (T : ℕ → ℝ) (n J : ℕ) (X : Observable)
    (k : ℕ) (x : Fin k → LatticeBond) : ℝ :=
  ∫ σ, mask B K n x * corrected (XY.freeState betaChi) T 1 n J x Finset.univ σ * X σ ∂vacuum

theorem kernel_eq (B K : ℕ) (T : ℕ → ℝ) (n J : ℕ) (X : Observable)
    (x : Fin k → LatticeBond) (hx : ∀ j, x j ∈ bonds B K n) :
    kernel B K T n J X k x =
      ∫ σ, corrected (XY.freeState betaChi) T 1 n J x Finset.univ σ * X σ ∂vacuum := by
  simp [kernel, mask, mark, hx]

theorem kernel_zero (B K : ℕ) (T : ℕ → ℝ) (n J : ℕ) (X : Observable)
    (x : Fin k → LatticeBond) (hx : ¬ ∀ j, x j ∈ bonds B K n) :
    kernel B K T n J X k x = 0 := by
  obtain ⟨j, hj⟩ := not_forall.mp hx
  have he : mask B K n x = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ j) (by simp [mark, hj])
  simp [kernel, he]

theorem coefficient (hn : Ring.Fits B K n) (T : ℕ → ℝ) (J : ℕ) (X : Observable) (k : ℕ) :
    coeff k (series B K T n (multiplier B K T n J) X) =
      mass 1 n (kernel B K T n J X k) / k.factorial := by
  rw [series, multiplier, Thermal.Dose.source, Thermal.Dose.Forest.series_mul]
  refine congrArg (· / (k.factorial : ℝ)) ?_
  let F (x : Fin k → LatticeBond) (σ : SpinConfiguration 2) :=
    mask B K n x * corrected (XY.freeState betaChi) T 1 n J x Finset.univ σ
  have hc (x : Fin k → LatticeBond) : Continuous (F x) :=
    continuous_const.mul (continuous_corrected _ _ _ _ _ _ _)
  have he (σ : SpinConfiguration 2) :
      mass 1 n (fun x => F x σ) =
        ∑ j ∈ Finset.range (k+1), (k.choose j : ℝ) * mass 1 n (counter B K T n J j) *
          heat B K T n σ ^ (k-j) := by
    simp only [F, ← mark_word, Thermal.Dose.Forest.word_mass, sum_mark hn]
  have he' : mass 1 n (kernel B K T n J X k) =
      ∫ σ, mass 1 n (fun x => F x σ) * X σ ∂vacuum := by
    simp only [mass, div_mul_eq_mul_div, Finset.sum_mul]
    have hi (x : Fin k → LatticeBond) : Integrable (fun σ => F x σ * X σ) vacuum :=
      ((hc x).mul X.continuous).integrable_of_hasCompactSupport (.of_compactSpace _)
    rw [integral_div, integral_finsetSum _ fun x _ => hi x]
    rfl
  rw [he']
  simp_rw [he, Finset.sum_mul, mul_assoc]
  have hi (j : ℕ) : Integrable (fun σ => (k.choose j : ℝ) *
      (mass 1 n (counter B K T n J j) * (heat B K T n σ ^ (k-j) * X σ))) vacuum :=
    (continuous_const.mul (continuous_const.mul
      (((continuous_heat B K T n).pow (k-j)).mul X.continuous))).integrable_of_hasCompactSupport
        (.of_compactSpace _)
  rw [integral_finsetSum _ fun j _ => hi j]
  simp_rw [integral_const_mul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Slot
