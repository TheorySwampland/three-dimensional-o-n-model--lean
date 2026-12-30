module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Insertion.Bound
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Transfer
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result

/-! Second moments of a bond of a row at all radii up to a multiple of the
scale of heating, in the critical unit at the same radius. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Insertion

open Critical MeasureTheory Filter StatisticalMechanics.PhaseDiagram
open NonGaussian (betaChi)
open Stress Stress.Fixed
open Detect (Row prediction)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
    {hS : IsRawField S}

theorem bond_reach (hν : IsFreeBoundaryState betaChi ν) (hp : p ≠ 0) (hb : Bond.Recovers ν hS p)
    {k₁ L A : ℝ} {k₀ : ℕ} (hk : 0 < k₁) (hf : Dose.Transport.Flow ν k₀ k₁) (hL : 0 ≤ L)
    (hA : 0 < A) :
    ∃ N : ℝ, ∃ l₀ n₀ : ℕ, 0 < N ∧ 0 < l₀ ∧ ∀ n : ℕ, n₀ ≤ n → ∀ t ∈ Set.Icc 0 L,
      ∀ μ : ProbabilityMeasure (SpinConfiguration 2), Row (temperature betaChi (Unit.T ν) n t) μ →
      ∀ (d : Fin 3) (h : ℕ), l₀ ≤ h → (h:ℝ) ≤ A * n →
        Factor (temperature betaChi (Unit.T ν) n t) (centered μ d) h (N * Unit.p ν h) := by
  obtain ⟨a,C,ha,ha',hC,hu⟩ := unit_ratio hν hp hb
  obtain ⟨r₀,D,hr₀,hD,B,hB,hs⟩ := Moment.second (ρ := a) (by linarith only [ha])
    (by linarith only [ha'])
  obtain ⟨G,hG,hnest⟩ := Detect.nested Current.bounded_twist
  obtain ⟨N,κ,hN,hκ,hκ',h⟩ := bond_bound hν hp hb hk hf hL
  have hP (j) := Unit.p_pos hν j
  have hC₀ : 0 < C := zero_lt_one.trans_le hC
  have hG₀ : 0 < G := zero_lt_one.trans_le hG
  let H := G * N * (C * (2 * A / κ)^a)
  let N' := max (max N H) (2 / Unit.p ν r₀)
  have hN' : 0 < N' := hN.trans_le ((le_max_left _ _).trans (le_max_left _ _))
  have hNN : N ≤ N' := (le_max_left _ _).trans (le_max_left _ _)
  have hHN : H ≤ N' := (le_max_right _ _).trans (le_max_left _ _)
  have h₂ : 2 ≤ N' * Unit.p ν r₀ := (div_le_iff₀ (hP _)).mp (le_max_right _ _)
  refine ⟨B * C * N',(D+1)*r₀,⌈2/κ⌉₊,by positivity,by positivity,?_⟩
  intro n hn t ht μ hμ d l hl hln
  have hn' : 2 ≤ κ * n := by
    have := (Nat.le_ceil (2/κ)).trans (Nat.cast_le.mpr hn)
    rwa [div_le_iff₀ hκ,mul_comm] at this
  have hsplit : D*r₀ + r₀ = (D+1)*r₀ := by ring
  have hall (j : ℕ) (hj : 1 ≤ j) (hjl : j ≤ l) :
      prediction (temperature betaChi (Unit.T ν) n t) (centered μ d) j ≤ N' * Unit.p ν j := by
    rcases le_or_gt (j:ℝ) (κ*n) with hjn | hjn
    · exact (h n t ht μ hμ d j hj hjn).trans (mul_le_mul_of_nonneg_right hNN (hP j).le)
    let m := ⌊κ*n⌋₊
    have hm : (m:ℝ) ≤ κ*n := Nat.floor_le (by linarith only [hn'])
    have hm' : κ*n < m + 1 := Nat.lt_floor_add_one _
    have hm₁ : (1:ℝ) < m := by linarith only [hm',hn']
    have hm₀ : 1 ≤ m := by exact_mod_cast hm₁.le
    have hmj : m ≤ j := Nat.cast_le.mp (hm.trans hjn.le)
    have hn₀ : (0:ℝ) < n := pos_of_mul_pos_right (zero_lt_two.trans_le hn') hκ.le
    have hq : (j:ℝ)/m ≤ 2*A/κ := by
      rw [div_le_div_iff₀ (zero_lt_one.trans hm₁) hκ]
      have h₁ := mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr hjl).trans hln) hκ.le
      refine h₁.trans ?_
      have h₂ : κ*n ≤ 2*m := by linarith only [hm',hm₁]
      calc
        _ = A * (κ*n) := by ring
        _ ≤ A * (2*m) := mul_le_mul_of_nonneg_left h₂ hA.le
        _ = _ := by ring
    calc
      _ ≤ G * prediction (temperature betaChi (Unit.T ν) n t) (centered μ d) m :=
        hnest _ μ hμ hm₀ hmj (centered_continuous μ d)
          (dependsOn_box_mono hm₀ (centered_depends μ d))
      _ ≤ G * (N * Unit.p ν m) := mul_le_mul_of_nonneg_left (h n t ht μ hμ d m hm₀ hm) hG₀.le
      _ ≤ G * (N * (C * (2*A/κ)^a * Unit.p ν j)) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ((hu m j hm₀ hmj).trans ?_)
          hN.le) hG₀.le
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow
          (by positivity) hq (by linarith only [ha])) hC₀.le) (hP j).le
      _ = H * Unit.p ν j := by unfold H; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hHN (hP j).le
  have hh := bond_factor hC hP hu hr₀ hB (hs _ inferInstance) (l := l) (by omega) (by omega) h₂ hall
  rwa [← mul_assoc (B*C)] at hh

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Insertion
