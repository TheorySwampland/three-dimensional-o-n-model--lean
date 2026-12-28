module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Marked.Visit.Annulus
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.ResidencePower.Geometry
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Outward.Window
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Multiple separated marks in the two residence boxes. The remote
magnetic endpoint is charged at the outer radius, whereas all double
charges use the record at the inner radius. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Marked.Transfer.Payment

open NonGaussian NearLeg ResidencePower StatisticalMechanics.PhaseDiagram
open Collision (State)
open Collision.Fusion (A)
open Bridge.Occupation (SeparatedCharge)
open Qualification (amplitude)
open Return (Active)

variable {ν : State} {ρ : ℝ} {D i R : ℕ} {b : Site}

private theorem distances (hg : 2 * extent D * 2^i ≤ R)
    (hb : b ∈ Encounter.cube (fun _ => 10 * (R : ℤ)) R) :
    8 * (2 : ℝ)^i ≤ R ∧ (R : ℝ) ≤ 4 * dist 0 b ∧
      ∀ y ∈ shell D (2^i), (2 : ℝ)^i ≤ 8 * dist 0 y ∧ (R : ℝ) ≤ 4 * dist b y := by
  have h₀ : 10 * (R : ℤ) ≤ b 0 := (Encounter.mem_cube.mp hb 0).1
  have h₁ := Long.Outward.norm_of_coord (x := b) (show R ≤ (b 0).natAbs by omega)
  have hi : 8 * (2 : ℕ)^i ≤ R :=
    (Nat.mul_le_mul_right _ (show 8 ≤ 2 * extent D by unfold extent; omega)).trans hg
  refine ⟨by exact_mod_cast hi, by rw [dist_zero_left]; linarith only [h₁, norm_nonneg b], ?_⟩
  intro y hy
  have hl : (2 : ℝ)^i ≤ ‖y‖ := by
    simpa only [Nat.cast_pow, Nat.cast_two] using Long.Outward.norm_of_coord (shell_le hy)
  have hu := Critical.mem_box_norm.mp (shell_subset D (2^i) hy)
  have hd : 2 * (↑(extent D * 2^i : ℕ) : ℝ) ≤ R := by
    rw [mul_assoc] at hg
    exact_mod_cast hg
  rw [dist_zero_left, dist_eq_norm]
  constructor
  · linarith only [hl, norm_nonneg y]
  · linarith only [h₁, hu, hd, norm_le_norm_sub_add b y, norm_nonneg (b-y)]

private theorem ledger (hν : Active ν) (hρ : 0 ≤ ρ) (D : ℕ)
    (hr : Charge.Regular (amplitude ν) (-ρ) ((2 : ℝ)^ρ) (2^i)) :
    budget ν ρ i ≤ (↑(extent D * 2^i : ℕ) : ℝ)^ρ * amplitude ν (2^i) := by
  have hw : width ν ρ i ≤ (2 : ℝ)^ρ * amplitude ν (2^i) :=
    (Long.Range.dyadicWeight_le_weight ..).trans ((Long.Range.regular_iff_weight (by positivity)).mp hr)
  rw [budget]
  refine (mul_le_mul_of_nonneg_left hw (by positivity : 0 ≤ ((2 : ℝ)^i)^ρ)).trans ?_
  rw [← mul_assoc, ← Real.mul_rpow (by positivity) (by positivity)]
  apply mul_le_mul_of_nonneg_right _ (hν.amplitude_pos _).le
  apply Real.rpow_le_rpow (by positivity) _ hρ
  rw [mul_comm]
  exact_mod_cast Nat.mul_le_mul_right (2^i) (show 2 ≤ extent D by unfold extent; omega)

/-- The coefficient of the separated moment, its lower normalization
and the magnetic endpoint estimate are uniform on the closed band. -/
theorem window (hρ : 0 ≤ ρ) (hr : ρ < 3) (D m : ℕ) :
    ∃ K C : ℝ, 0 < K ∧ 0 < C ∧ ∀ (β : Band) (i j : ℕ) (b : Site),
      let ν := XY.freeState (β : ℝ)
      let r : ℕ := 2^i
      let R : ℕ := 2^j
      2 * extent D * r ≤ R → b ∈ Encounter.cube (fun _ => 10 * (R : ℤ)) R →
      Charge.Regular (amplitude ν) (-ρ) ((2 : ℝ)^ρ) r →
      1 ≤ K * ((↑(extent D * r : ℕ) : ℝ)^ρ * amplitude ν r)^m ∧
      twoPoint ν b ≤ C * A ν R ∧ ∀ l : ℕ, 1 ≤ l → l ≤ extent D * r →
        SeparatedCharge ν 0 b (shell D r) m l
          (K * ((↑(extent D * r : ℕ) : ℝ)^ρ * amplitude ν r)^m *
            ((l : ℝ)^(-ρ))^m * (C * A ν R)) := by
  obtain ⟨Z, hZ, hz⟩ := Ratio.Window.uniform hρ hr
  obtain ⟨Q, hQ, hq⟩ := Ratio.Window.separated_charge hρ m (extent D)
  let K := max Q (1 / Marked.Visit.floor^m)
  have hK : 0 < K := hQ.trans_le (le_max_left _ _)
  refine ⟨K, Marked.Visit.price Z, hK, Marked.Visit.price_pos hZ, ?_⟩
  intro β i j b ν r R hg hb hreg
  have hν := Active.band β
  obtain ⟨hi, hd, hs⟩ := distances hg hb
  have he := Marked.Visit.ends hν hZ (hz β) (by unfold R; positivity : 0 < R) hi hd hs
  have ht := ledger hν hρ D hreg
  refine ⟨?_, by simpa only [sub_zero] using he.root, ?_⟩
  · have h₀ := Marked.Visit.floor_pos
    have hu : 1 / Marked.Visit.floor^m ≤ K := le_max_right _ _
    exact ((div_le_iff₀ (pow_pos h₀ m)).mp hu).trans
      (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ h₀.le ((Marked.Visit.floor_le β ρ i).trans ht) m) hK.le)
  intro l hl hu
  have hw := Ratio.Window.budget_pos hν ρ i
  exact ((hq β he l hl hu).mono (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul (le_max_left _ _)
      (pow_le_pow_left₀ hw.le ht m) (pow_nonneg hw.le m) hK.le) (by positivity)) he.pay)).1

/-- The shell bound with the two uniform constants combined. -/
theorem separated (hρ : 0 ≤ ρ) (hr : ρ < 3) (D m : ℕ) :
    ∃ K > (0 : ℝ), ∀ (β : Band) (i j : ℕ) (b : Site),
      let ν := XY.freeState (β : ℝ)
      let r : ℕ := 2^i
      let R : ℕ := 2^j
      2 * extent D * r ≤ R → b ∈ Encounter.cube (fun _ => 10 * (R : ℤ)) R →
      Charge.Regular (amplitude ν) (-ρ) ((2 : ℝ)^ρ) r →
      ∀ l : ℕ, 1 ≤ l → l ≤ extent D * r →
        SeparatedCharge ν 0 b (shell D r) m l
          (K * ((↑(extent D * r : ℕ) : ℝ)^ρ * amplitude ν r)^m *
            ((l : ℝ)^(-ρ))^m * A ν R) := by
  obtain ⟨K, C, hK, hC, h⟩ := window hρ hr D m
  refine ⟨K*C, mul_pos hK hC, ?_⟩
  intro β i j b ν r R hg hb hreg l hl hu X Y hm hy hs hf
  exact ((h β i j b hg hb hreg).2.2 l hl hu X Y hm hy hs hf).trans_eq (by ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Marked.Transfer.Payment
