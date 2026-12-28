module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Sector.First
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Seminorm
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Observable.Prediction

/-!
# Quadratic transfer for a reading odd in one coordinate mirror

The first-moment control passes from the mirror norm to the wall. The
three coordinate directions are equivalent by a permutation, and a
reading odd under central inversion is the sum of three readings, each
odd in one coordinate mirror.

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
open scoped Topology

open QFTInfra.Lattice.MaximalCorrelation (signedPermutation)
open Stress (direction)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {X Y Z : Observable} {r s t h L : ℕ}
  {K : ℝ}

/-- Two powers of the radius, for all readings of one class. -/
def Loses (P : Parity) (K : ℝ) (N : ℕ) : Prop :=
  ∀ r : ℕ, N ≤ r → ∀ X, Test r X P → ∀ L : ℕ, r ≤ L →
    (L : ℝ) ^ 2 * prediction X L ≤ K * ((r : ℝ) ^ 2 * prediction X r)

theorem normal_loses (hν : IsFreeBoundaryState betaChi ν) (ht : BoundedTwist)
    (hs : Report.SingleBox ν) (hd : OddDetection ν) :
    ∃ K : ℝ, 0 < K ∧ ∃ N : ℕ, Loses (single 0) K N := by
  obtain ⟨A, hA, hc⟩ := control hν ht hs hd
  obtain ⟨F, hF, N, hN, hf⟩ := first hν ht
  obtain ⟨C, hC, hw⟩ := Shell.transfers hν ht (by norm_num : (0 : ℝ) ≤ 2)
  obtain ⟨D, hD, hp⟩ := predictionComparison ht
  obtain ⟨M, hM⟩ := eventually_atTop.mp (hc.and (hw.and hp))
  let B := max A 1
  let E := F * B
  have hB : 0 < B := lt_max_of_lt_left hA
  have hE : 0 < E := mul_pos hF hB
  refine ⟨max (100 * D) (C * (25 * D + E)), lt_max_of_lt_left (by positivity),
    max N (max M 1), ?_⟩
  intro r hr X hX L hL
  have hr₀ : 0 < r := by omega
  have hrM : M ≤ r := by omega
  have hm := prediction_nonneg X r
  have hx (k : ℕ) (hk : r ≤ k) : prediction X k ≤ D * prediction X r :=
    (hM r hrM).2.2 X hX.bounded hX.support k hk
  rcases le_or_gt (2 * (5 * r)) L with hl | hl
  · have hmir : ∀ h : ℕ, 2 * (5 * r) ≤ h → h ≤ L → (h : ℝ) ^ (2 : ℝ) * mirror ν X h ≤
        E * ((r : ℝ) ^ 2 * prediction X r) := by
      intro h h₁ _
      have hh : (0 : ℝ) < h := by exact_mod_cast (by omega : 0 < h)
      have hctl (s : ℕ) (hs : r ≤ s) (hs' : s ≤ h) : Control ν B 2 s h (single 0) := by
        intro Y m hY hm₀ hm₆
        refine ((hM s (hrM.trans hs)).1 h hs' Y m hY hm₀ hm₆).trans ?_
        unfold bound
        gcongr
        exact le_max_left _ _
      have h₂ := hf (single 0) B (le_max_right _ _) r h (by omega) (by omega) hctl X hX
      rw [Real.rpow_two]
      calc
        _ ≤ (h : ℝ) ^ 2 * (F * B * ((r : ℝ) / h) ^ 2 * prediction X r) :=
          mul_le_mul_of_nonneg_left h₂ (by positivity)
        _ = _ := by unfold E; field_simp
    have h₃ := (hM (5 * r) (by omega)).2.1 L hl X hX.bounded
      (dependsOn_box_mono (by omega) hX.support) (E * ((r : ℝ) ^ 2 * prediction X r))
      (by positivity) hmir
    rw [Real.rpow_two, Real.rpow_two] at h₃
    refine h₃.trans (le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)))
    have h₄ := mul_le_mul_of_nonneg_left (hx (5 * r) (by omega))
      (by positivity : 0 ≤ (((5 * r : ℕ) : ℝ)) ^ 2)
    calc
      _ ≤ C * ((((5 * r : ℕ) : ℝ)) ^ 2 * (D * prediction X r) +
          E * ((r : ℝ) ^ 2 * prediction X r)) := by gcongr
      _ = _ := by push_cast; ring
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
    have hl' : (L : ℝ) ≤ 10 * r := by exact_mod_cast (by omega : L ≤ 10 * r)
    calc
      _ ≤ (10 * (r : ℝ)) ^ 2 * (D * prediction X r) :=
        mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) hl' 2) (hx L hL)
          (prediction_nonneg _ _) (by positivity)
      _ = _ := by ring

/-- Exchange of the first coordinate with coordinate i. -/
def swap (i : Fin 3) : Site → Site :=
  signedPermutation (Equiv.swap 0 i) (direction ∘ fun _ => true)

theorem swap_apply (i k : Fin 3) (x : Site) : swap i x k = x (Equiv.swap 0 i k) := by
  simp [swap, signedPermutation, direction]

theorem swap_mem {i : Fin 3} {x : Site} (hx : x ∈ box r) : swap i x ∈ box r := by
  rw [StatisticalMechanics.PhaseDiagram.Pressure.box_mem_iff]
  intro k
  rw [swap_apply]
  exact (StatisticalMechanics.PhaseDiagram.Pressure.box_mem_iff _ _).mp hx _

theorem swap_point (i : Fin 3) (x : Site) :
    (Parity.axial 0).point (swap i x) = swap i ((Parity.axial i).point x) := by
  funext k
  have h : Equiv.swap 0 i k = i ↔ k = 0 := by
    rw [Equiv.swap_apply_eq_iff, Equiv.swap_apply_right]
  simp only [swap_apply, Parity.point, Parity.axial, h]

theorem test_swap {i : Fin 3} (hX : Test r X (single i)) :
    Test r (fun σ => X (σ ∘ swap i)) (single 0) := by
  refine test_single (hX.bounded.reindex _) ?_ ?_ ?_
  · intro σ τ he
    exact hX.support fun x hx => he _ (swap_mem hx)
  · intro σ
    rw [negate_comp, Test.negate hX]
  · intro σ
    rw [← hX.odd]
    exact congrArg X (funext fun x => congrArg σ (swap_point i x))

theorem swap_prediction (i : Fin 3) (X : Observable) (n : ℕ) :
    prediction (fun σ => X (σ ∘ swap i)) n = prediction X n :=
  prediction_signedPermutation X n _ _

theorem Loses.axis {N : ℕ} (h : Loses (single 0) K N) (i : Fin 3) : Loses (single i) K N := by
  intro r hr X hX L hL
  simpa only [swap_prediction] using h r hr _ (test_swap hX) L hL

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Sector
end
