module

public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Transfer.Zero
public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Smooth.Result

/-! Finite-order transfer on the lattice. The initial high moment of
the undifferentiated reading is propagated first. Each higher difference
enters the wall estimate only through its first absolute moment.
This permits any fixed number of differences at the final wall. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Transfer

open MeasureTheory QuantumFieldTheory.SpinField
open Planar.Stress.Fixed (Observable)
open Planar.Stress.Fixed.Construction.Displacement (differences)
open Planar.Stress.Fixed.Shell (mirror)
open Planar.Scaling.Thermal
open Detect (Row prediction)
open Heated.Rigid.Truncate (high)
open QFTInfra.LatticeMaximalCorrelation renaming shift → moveRead

theorem transport (P p k : ℕ) (hP : 128 ≤ P) (hp : 0 < p) (hp' : 2*p ≤ P)
    {ζ : ℝ} (hζ : 0 ≤ ζ) (hζ' : ζ ≤ 95/32) :
    ∃ m s₀ : ℕ, ∃ C > (0:ℝ), ∀ {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration 2)}, Row β ν →
      ∀ {s n : ℕ} {X : Observable} {A : ℝ}, s₀ ≤ s → 1 ≤ s → 2*s ≤ n → 0 ≤ A →
      Continuous X → DependsOn X (box (s/2) : Set Site) →
      (∀ J : List (Fin 3), J.length ≤ m → (s:ℝ)^(ζ+J.length) * high β P (differences J X) s ≤ A) →
      (∀ h : ℕ, 2*s ≤ h → h ≤ n → (h:ℝ)^ζ * mirror ν X h ≤ A) →
      ∀ I : List (Fin 3), I.length ≤ k → (n:ℝ)^(ζ+I.length) * high β p (differences I X) n ≤ C*A := by
  obtain ⟨m,W,C,hW,hC,hc⟩ := Smooth.control P p k hp hp'
  obtain ⟨s₁,D,hD,hd⟩ := moved_zero P hP hζ hζ'
  obtain ⟨s₂,F,hF,hf⟩ := moved_first hζ m
  let L := max D F
  have hL : 0 < L := lt_max_of_lt_left hD
  refine ⟨m,max (max s₁ s₂) (max (2*m) W),C*L,mul_pos hC hL,?_⟩
  intro β ν hν s n X A h₀ hs hn hA hX hx hi hm I hI
  have hn' : 0 < (n:ℝ) := Nat.cast_pos.mpr (by omega)
  let B := L*A / (n:ℝ)^ζ
  have hB : 0 ≤ B := by unfold B; positivity
  have hz : (s:ℝ)^ζ * high β P X s ≤ A := by
    simpa only [List.length_nil,Nat.cast_zero,add_zero,differences] using hi [] (Nat.zero_le _)
  have hh := hd hν (by omega : s₁ ≤ s) hs hn hA hX
    (hx.mono (Finset.coe_subset.mpr (Critical.Cut.box_subset (by omega : s/2 ≤ s)))) hz hm
  have h₁ (u : Site) (hu : u ∈ box (n/8)) : high β P (moveRead u X) n ≤ B :=
    (hh u hu).trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left ..) hA) (by positivity))
  have hl := hf hν (by omega : s₂ ≤ s) hs (by omega : s/2+m ≤ s) hn (by omega : 0 < P)
    hA hX hx hi hm
  have h₂ (J : List (Fin 3)) (hJ : J.length ≤ m) (u : Site) (hu : u ∈ box (n/8)) :
      prediction β (moveRead u (differences J X)) n ≤ B / (n:ℝ)^J.length :=
    (hl J hJ u hu).trans (div_le_div_of_nonneg_right (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right ..) hA) (by positivity)) (by positivity))
  have hu := hc (by omega : W ≤ n) hB hX h₁ h₂ I hI
  rw [Real.rpow_add hn',Real.rpow_natCast]
  refine (mul_le_mul_of_nonneg_left hu
    (by positivity : 0 ≤ (n:ℝ)^ζ * (n:ℝ)^I.length)).trans_eq ?_
  unfold B
  field_simp

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Transfer
