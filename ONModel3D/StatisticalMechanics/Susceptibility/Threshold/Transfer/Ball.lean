module

public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Transfer.Weighted
public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Projection.Mirror
public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Projection.Envelope

/-! Pass from the Hilbert norm of the prediction outside a Euclidean ball
to arbitrary finite moments of the free cube prediction. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Transfer

open QuantumFieldTheory.SpinField
open Planar.Scaling.Thermal
open Detect (Row)
open Heated.Rigid.Truncate (high)
open Projection (State D)
open Synchronous (Reading)

variable {β ζ A : ℝ} {ν : State} {s n : ℕ} {X : Reading}

theorem mirror_bound (hν : Row β ν) (hs : 1 ≤ s)
    (hx : DependsOn X (box s : Set Site))
    (hm : ∀ l : ℝ, s ≤ l → l ≤ n → l^ζ * D ν X l ≤ A) :
    ∀ h : ℕ, 2*s ≤ h → h ≤ n → (h:ℝ)^ζ * Planar.Stress.Fixed.Shell.mirror ν X h ≤ A := by
  intro h hh hn
  have hl := hx.mono (Finset.coe_subset.mpr (Critical.Cut.box_subset (by omega : s ≤ h)))
  have he := Projection.mirror_le (X := X) hν.gibbs hν.reflected (by omega : 0 < h) hl
  exact (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ (h:ℝ)^ζ)).trans
    (hm h (Nat.cast_le.mpr (by omega)) (Nat.cast_le.mpr hn))

theorem ball (P p : ℕ) (hP : 128 ≤ P) (hp : 0 < p) (hle : p ≤ P)
    {ζ : ℝ} (hζ : 0 ≤ ζ) (hζ' : ζ ≤ 95/32) :
    ∃ s₀ : ℕ, ∃ C > (0:ℝ), ∀ {β : ℝ} {ν : State}, Row β ν →
      ∀ {s n : ℕ} {X : Reading} {A : ℝ}, s₀ ≤ s → 1 ≤ s → s ≤ n → 0 ≤ A →
      DependsOn X (box s : Set Site) → (s:ℝ)^ζ * high β P X s ≤ A →
      (∀ l : ℝ, s ≤ l → l ≤ n → l^ζ * D ν X l ≤ A) →
      (n:ℝ)^ζ * high β p X n ≤ C*A := by
  obtain ⟨s₀,C,hC,hc⟩ := zero_of_le P p hP hp hle hζ hζ'
  refine ⟨s₀,C,hC,?_⟩
  intro β ν hν s n X A h₀ hs hn hA hx hi hm
  exact hc hν h₀ hs hn hA X.continuous hx hi (mirror_bound hν hs hx hm)

theorem dyadic (P p : ℕ) (hP : 128 ≤ P) (hp : 0 < p) (hle : p ≤ P)
    {ζ : ℝ} (hζ : 0 ≤ ζ) (hζ' : ζ ≤ 95/32) :
    ∃ s₀ : ℕ, ∃ C > (0:ℝ), ∀ {β : ℝ} {ν : State}, Row β ν →
      ∀ {s n k : ℕ} {X : Reading} {A : ℝ}, s₀ ≤ s → 1 ≤ s → s ≤ n → (n:ℝ) ≤ 2^k*s →
      0 ≤ A → DependsOn X (box s : Set Site) → (s:ℝ)^ζ * high β P X s ≤ A →
      (∀ j ≤ k, ((2:ℝ)^j*s)^ζ * D ν X ((2:ℝ)^j*s) ≤ A) →
      (n:ℝ)^ζ * high β p X n ≤ C*A := by
  obtain ⟨s₀,C,hC,hc⟩ := ball P p hP hp hle hζ hζ'
  refine ⟨s₀,C*2^ζ,by positivity,?_⟩
  intro β ν hν s n k X A h₀ hs hn hk hA hx hi hm
  rw [mul_assoc C]
  have hh : A ≤ 2^ζ * A := le_mul_of_one_le_left hA (Real.one_le_rpow one_le_two hζ)
  exact hc hν h₀ hs hn (hA.trans hh) hx (hi.trans hh) fun r hr hr' =>
    Projection.envelope hζ hs hm hr (hr'.trans hk)

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Transfer
