module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Sector.Recede
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Sector.Block

/-!
# Repeated differences of one block

Each difference by a displacement gains the ratio of the displacement to
the radius. The displacement bound for the mirror norm passes to the
prediction by the transfer with a large power. All radii are measured
from the larger of the displacement and the extent of the block.

-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Sector

open Critical NonGaussian MeasureTheory Filter
open Stress.Fixed Stress.Fixed.Construction
open Stress.Fixed.Construction.Displacement
open Stress.Fixed.Construction.Displacement.Odd
open Shell (mirror mirror_nonneg)
open StatisticalMechanics.PhaseDiagram (rotateConfig)
open QFTInfra.LatticeMaximalCorrelation (shift axisReflection)
open Displacement.Fold (both pair side window scale top offset M skew)
open Displacement.Posterior (Local)
open Displacement.Report.Projection (turn)
open scoped Topology

open Gap.Compact (ApartAt)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {X : Observable} {e l n k : ℕ}
  {u : Site} {w : ℕ → ℝ} {κ D : ℝ}

/-- The difference between the translate and the reading. -/
def step (u : Site) (X : Observable) : Observable := shift u X - X

/-- The profile grows after multiplication with the power κ, beyond the extent e. -/
def Rises (κ : ℝ) (e : ℕ) (w : ℕ → ℝ) : Prop :=
  ∀ m n : ℕ, e ≤ m → m ≤ n → (m : ℝ) ^ κ * w m ≤ (n : ℝ) ^ κ * w n

theorem Rises.back (hw : Rises κ e w) (hκ : 0 ≤ κ) {m n : ℕ} {c : ℝ} (hc : 0 ≤ c) (he : e ≤ m)
    (hm : 0 < m) (hmn : m ≤ n) (hn : (n : ℝ) ≤ c * m) (h0 : 0 ≤ w n) : w m ≤ c ^ κ * w n := by
  have hm₀ : (0 : ℝ) < m := by exact_mod_cast hm
  have hp := Real.rpow_pos_of_pos hm₀ κ
  refine le_of_mul_le_mul_left ((hw m n he hmn).trans ?_) hp
  calc
    _ ≤ (c * m) ^ κ * w n := mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow (Nat.cast_nonneg n) hn hκ) h0
    _ = _ := by rw [Real.mul_rpow hc hm₀.le]; ring

theorem step_bounded (hX : IsBoundedObservable X) (u : Site) (i : ℕ) :
    IsBoundedObservable ((step u)^[i] X) := by
  induction i with
  | zero => exact hX
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    exact (ih.translate u).sub ih

theorem step_box (hν : IsFreeBoundaryState betaChi ν) (hX : InBox ν e X) (hu : u ∈ box l)
    (i : ℕ) : InBox ν (e + i * l) ((step u)^[i] X) := by
  induction i with
  | zero => simpa using hX
  | succ i ih =>
    rw [Function.iterate_succ_apply', show e + (i + 1) * l = e + i * l + l by ring]
    exact (ih.move hν hu).sub (ih.enlarge (Nat.le_add_right _ _))

theorem three_pow (i : ℕ) : i + 1 ≤ 3 ^ i := by
  induction i with
  | zero => simp
  | succ i ih => rw [pow_succ]; omega

/-- Repeated differences in the mirror norm. -/
theorem step_mirror (hν : IsFreeBoundaryState betaChi ν) (hD : 0 < D)
    (hm : ∀ r : ℕ, 0 < r → ∀ X, Measurable X → MemLp X 2 ν.toMeasure →
      DependsOn X (box r : Set Site) → ∀ s : ℕ, 8 * r < s → mirror ν X s ≤ D * prediction X r)
    (hκ : 0 ≤ κ) (hw : Rises κ e w) (hw₀ : ∀ n, e ≤ n → 0 ≤ w n) (he : 1 ≤ e)
    (hX : InBox ν e X) (hp : ∀ n, e ≤ n → prediction X n ≤ w n) (hu : u ∈ box l) (i : ℕ) :
    ∀ h : ℕ, 18 * 3 ^ i * max e l ≤ h → mirror ν ((step u)^[i] X) h ≤
      D * 18 ^ κ * (9 * rate * 3 ^ κ) ^ i * (3 : ℝ) ^ (i * i) *
        (((max e l : ℕ) : ℝ) / h) ^ i * w h := by
  have hq := rate_pos
  induction i with
  | zero =>
    intro h hh
    have hem : e ≤ max e l := le_max_left _ _
    have h₁ : e ≤ h / 9 := by omega
    have h₂ := hm (h / 9) (by omega) X hX.measurable hX.memLp
      ((hX.enlarge h₁).dependsOn) h (by omega)
    have h₃ := hw.back hκ (c := 18) (by norm_num) h₁ (by omega) (Nat.div_le_self h 9)
      (by exact_mod_cast (by omega : h ≤ 18 * (h / 9))) (hw₀ h (by omega))
    simp only [Function.iterate_zero, id_eq, pow_zero, mul_one, zero_mul]
    refine h₂.trans ((mul_le_mul_of_nonneg_left ((hp _ h₁).trans h₃) hD.le).trans_eq ?_)
    ring
  | succ i ih =>
    intro h hh
    let m := max e l
    have hem : e ≤ m := le_max_left _ _
    have hlm : l ≤ m := le_max_right _ _
    have hm₀ : 1 ≤ m := he.trans hem
    have hpow : 1 ≤ 3 ^ i := Nat.one_le_pow _ _ (by norm_num)
    have hbase : 18 * 3 ^ (i + 1) * m = 3 * (18 * 3 ^ i * m) := by rw [pow_succ]; ring
    have hlow : 18 * m ≤ 18 * 3 ^ i * m := by
      rw [Nat.mul_assoc]
      exact Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (by omega))
    change 18 * 3 ^ (i + 1) * m ≤ h at hh
    rw [hbase] at hh
    have hsup : 8 * (e + i * l) ≤ h := by
      have h₁ : e + i * l ≤ (i + 1) * m := by
        calc
          _ ≤ m + i * m := Nat.add_le_add hem (Nat.mul_le_mul_left i hlm)
          _ = _ := by ring
      have h₂ : (i + 1) * m ≤ 3 ^ i * m := Nat.mul_le_mul_right m (three_pow i)
      have h₃ : 18 * 3 ^ i * m = 18 * (3 ^ i * m) := Nat.mul_assoc _ _ _
      omega
    have h₁ := change_le hν (step_box hν hX hu i) hsup (by omega : 8 * l ≤ h) (by omega) hu
    have h₂ := ih (h / 2) (show 18 * 3 ^ i * m ≤ h / 2 by omega)
    have h₃ := hw.back hκ (c := 3) (by norm_num) (by omega : e ≤ h / 2) (by omega)
      (Nat.div_le_self h 2) (by exact_mod_cast (by omega : h ≤ 3 * (h / 2))) (hw₀ h (by omega))
    have hh₀ : (0 : ℝ) < h := by exact_mod_cast (by omega : 0 < h)
    have hh₂ : (0 : ℝ) < ((h / 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < h / 2)
    have h₄ : ((m : ℝ) / ((h / 2 : ℕ) : ℝ)) ≤ 3 * ((m : ℝ) / h) := by
      rw [← mul_div_assoc, div_le_div_iff₀ hh₂ hh₀]
      have : (h : ℝ) ≤ 3 * ((h / 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : h ≤ 3 * (h / 2))
      calc
        (m : ℝ) * h ≤ m * (3 * ((h / 2 : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_left this (Nat.cast_nonneg m)
        _ = _ := by ring
    have hwh := hw₀ h (by omega)
    rw [Function.iterate_succ_apply']
    refine h₁.trans ?_
    have hl' : (l : ℝ) ≤ m := by exact_mod_cast hlm
    calc
      _ ≤ 3 * rate * m / h * (D * 18 ^ κ * (9 * rate * 3 ^ κ) ^ i * (3 : ℝ) ^ (i * i) *
          (3 * ((m : ℝ) / h)) ^ i * (3 ^ κ * w h)) := by
        refine mul_le_mul (by gcongr) (h₂.trans ?_) (mirror_nonneg ..) (by positivity)
        refine mul_le_mul (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (by positivity) h₄ i) (by positivity)) h₃
            (hw₀ _ (by omega)) (by positivity)
      _ = 1 / 3 * (D * 18 ^ κ * (9 * rate * 3 ^ κ) ^ (i + 1) * (3 : ℝ) ^ (i * i + i) *
          ((m : ℝ) / h) ^ (i + 1) * w h) := by
        rw [mul_pow, pow_succ (9 * rate * 3 ^ κ), pow_succ ((m : ℝ) / h), pow_add]
        ring
      _ ≤ D * 18 ^ κ * (9 * rate * 3 ^ κ) ^ (i + 1) * (3 : ℝ) ^ (i * i + i) *
          ((m : ℝ) / h) ^ (i + 1) * w h :=
        mul_le_of_le_one_left (by positivity) (by norm_num)
      _ ≤ _ := by
        have : (3 : ℝ) ^ (i * i + i) ≤ 3 ^ ((i + 1) * (i + 1)) :=
          pow_le_pow_right₀ (by norm_num) (by nlinarith)
        gcongr

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Sector
end
