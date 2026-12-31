module

public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Transfer.Mirror
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Transfer
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Gain.Basic

/-! The first absolute moment of each translation difference on arbitrary
larger free walls. Keep the real exponent of the original envelope. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Transfer

open MeasureTheory QuantumFieldTheory.SpinField
open Planar.Stress.Fixed (Observable IsBoundedObservable)
open Planar.Stress.Fixed.Construction.Displacement (differences inBox_bounded)
open Planar.Stress.Fixed.Shell (mirror)
open Planar.Scaling.Thermal
open Detect (Row prediction prediction_nonneg)

variable {ζ q A : ℝ} {s n L : ℕ}

private theorem short {x y D : ℝ} (hq : 0 ≤ q) (hn : n ≤ L*s) (hy : 0 ≤ y)
    (hD : 0 ≤ D) (hx : (s:ℝ)^q * x ≤ A) (he : y ≤ D*x) :
    (n:ℝ)^q * y ≤ ((L:ℝ)^q * D) * A := by
  have ht : (n:ℝ) ≤ L * (s:ℝ) := by exact_mod_cast hn
  refine (mul_le_mul (Real.rpow_le_rpow (by positivity) ht hq) he hy (by positivity)).trans ?_
  rw [Real.mul_rpow (by positivity) (by positivity)]
  refine (le_of_eq ?_).trans (mul_le_mul_of_nonneg_left hx
    (by positivity : 0 ≤ (L:ℝ)^q * D))
  ring

/-- On short intervals compare nested predictions. Beyond the reserved
margin apply the single-mirror transfer at the full exponent. -/
private theorem envelope (hq : 0 ≤ q) (K : ℕ) (hK : 0 < K) (M : ℝ) (hM : 0 < M) :
    ∃ C > (0:ℝ), ∀ {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration 2)}, Row β ν →
      ∀ {s n : ℕ} {Y : Observable} {A : ℝ}, 1 ≤ s → s ≤ n → 0 ≤ A → Continuous Y →
      DependsOn Y (box s : Set Site) → (s:ℝ)^q * prediction β Y s ≤ A →
      (∀ h : ℕ, K*s ≤ h → h ≤ n → (h:ℝ)^q * mirror ν Y h ≤ M*A) →
      (n:ℝ)^q * prediction β Y n ≤ C*A := by
  obtain ⟨D,hD,hd⟩ := Detect.nested Planar.Current.bounded_twist
  obtain ⟨F,hF,hf⟩ := Detect.transfer Planar.Current.bounded_twist hq
  have hd' := zero_lt_one.trans_le hD
  let B := ((↑(2*K:ℕ):ℝ)^q * D)
  have hb : 0 < B := by unfold B; positivity
  refine ⟨max B (F * (B+M)),lt_max_of_lt_left hb,?_⟩
  intro β ν hν s n Y A hs hn hA hy hY h₀ hm
  have hshort (j : ℕ) (hj : s ≤ j) (hl : j ≤ 2*K*s) :
      (j:ℝ)^q * prediction β Y j ≤ B*A :=
    short hq hl (prediction_nonneg ..) hd'.le h₀ (hd β ν hν hs hj hy hY)
  rcases le_total n (2*K*s) with h|h
  · exact (hshort n hn h).trans (mul_le_mul_of_nonneg_right (le_max_left ..) hA)
  have hks : s ≤ K*s := Nat.le_mul_of_pos_left s hK
  rw [mul_assoc] at h
  have hstart := hshort (K*s) hks (by rw [mul_assoc]; omega)
  have hmain := hf β ν hν (K*s) n Y (M*A) (hs.trans hks) h hy
    (hY.mono (Finset.coe_subset.mpr (Critical.Cut.box_subset hks))) (by positivity)
    (fun j hj hl => hm j (by omega) hl)
  refine hmain.trans (le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right ..) hA))
  rw [mul_assoc F,add_mul]
  exact mul_le_mul_of_nonneg_left (add_le_add hstart le_rfl) hF.le

theorem first_exact (hζ : 0 ≤ ζ) (k : ℕ) :
    ∃ C > (0:ℝ), ∀ {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration 2)}, Row β ν →
      ∀ {s n a : ℕ} {X : Observable} {A : ℝ} {I : List (Fin 3)}, 1 ≤ s → a+k ≤ s →
      s ≤ n → 0 ≤ A → Continuous X → DependsOn X (box a : Set Site) → I.length = k →
      (s:ℝ)^(ζ+k) * prediction β (differences I X) s ≤ A →
      (∀ h : ℕ, 2*s ≤ h → h ≤ n → (h:ℝ)^ζ * mirror ν X h ≤ A) →
      (n:ℝ)^(ζ+k) * prediction β (differences I X) n ≤ C*A := by
  obtain ⟨M,hM,hm⟩ := mirror_order hζ k
  obtain ⟨C,hC,hc⟩ := envelope (by positivity : 0 ≤ ζ+k) (2^(k+1)) (by positivity) M hM
  refine ⟨C,hC,?_⟩
  intro β ν hν s n a X A I hs ha hn hA hX hx hi h₀ h
  have hl := inBox_bounded ν (IsBoundedObservable.of_continuous hX) hx
  exact hc hν hs hn hA (continuous_differences hX I)
    (differences_local hν hl I (by omega : a+I.length ≤ s)).dependsOn h₀
    fun j hj hj' => hm hν hs ha hj hl hi fun l h₁ h₂ => h l h₁ (h₂.trans hj')

/-- A single constant for all directions and all orders up to m. -/
theorem first (hζ : 0 ≤ ζ) (m : ℕ) :
    ∃ C > (0:ℝ), ∀ {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration 2)}, Row β ν →
      ∀ {s n a : ℕ} {X : Observable} {A : ℝ} {I : List (Fin 3)}, 1 ≤ s → a+m ≤ s →
      s ≤ n → 0 ≤ A → Continuous X → DependsOn X (box a : Set Site) → I.length ≤ m →
      (s:ℝ)^(ζ+I.length) * prediction β (differences I X) s ≤ A →
      (∀ h : ℕ, 2*s ≤ h → h ≤ n → (h:ℝ)^ζ * mirror ν X h ≤ A) →
      (n:ℝ)^(ζ+I.length) * prediction β (differences I X) n ≤ C*A := by
  choose C hC hc using first_exact hζ
  refine ⟨1 + ∑ j ∈ Finset.range (m+1), C j,
    add_pos_of_pos_of_nonneg one_pos (Finset.sum_nonneg fun i _ => (hC i).le),?_⟩
  intro β ν hν s n a X A I hs ha hn hA hX hx hi h₀ h
  have hu := hc I.length hν hs (by omega : a + I.length ≤ s) hn hA hX hx
    (rfl : I.length = I.length) h₀ h
  refine hu.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_of_le zero_le_one ?_) hA)
  exact Finset.single_le_sum (f := C) (fun i _ => (hC i).le) (Finset.mem_range.mpr (by omega))

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Transfer
