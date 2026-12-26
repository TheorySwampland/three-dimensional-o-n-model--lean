module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.Slice.Definition
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.Slice.Full
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.Slice.Trial
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.History.Slow

/-! Short intervals only need a weak mass record and a slow increase
of the running loss. The comparison of the two ordinary probes uses
the opposite orientation bound at this scale alone. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.Slice

open History Filter MeasureTheory NonGaussian
open NonGaussian.Bridge NonGaussian.Threshold NonGaussian.Qualification
open NonGaussian.Relative NonGaussian.Relative.Probe

variable {ν : State} {ρ C κ : ℝ}

theorem two (hν : IsFreeBoundaryState betaChi ν)
    (hρ : 0 ≤ ρ) (hr : ρ < 3) (hC : 1 ≤ C) (hκ : 0 < κ) :
    ∃ c : ℝ, 0 < c ∧ ∀ i : ℕ, 1 ≤ i →
      Charge.Regular (amplitude ν) (-ρ) C (2^i) →
      κ * boxDensity ν (2^i) ≤ axial ν (2^i) →
      ∀ U V : Finset Site, U ⊆ box (8*2^i) → V ⊆ box (8*2^i) → Large (2^i) U → Large (2^i) V →
        c * boxSum ν (2^i) * duration ν ρ i ≤ ∑ x ∈ U, ∑ y ∈ V, fourPoint ν 0 0 x y := by
  obtain ⟨d,hd,h⟩ := single hν hρ hr hC hκ
  refine ⟨d/4, by positivity, fun i hi he ha U V hu hv hu' hv' => ?_⟩
  have hb := Finset.sum_le_sum fun y hy => h i hi he ha U hu hu' y (hv hy)
  rw [Finset.sum_const,nsmul_eq_mul,Finset.sum_comm] at hb
  have hp := boxSum_pos hν (2^i)
  have hw := NearLeg.width_pos hν ρ i
  refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_right hv'
    (show 0 ≤ d * boxSum ν (2^i) * NearLeg.width ν ρ i by positivity)).trans hb)
  unfold duration
  push_cast
  ring

theorem probe (hν : IsFreeBoundaryState betaChi ν) :
    ∃ (L : ℕ) (c : ℝ), 16 ≤ L ∧ 0 < c ∧ ∀ᶠ i : ℕ in atTop,
      Height.Local.outerRecord ν i → short ν i → Lower ν (23/8) i L c := by
  obtain ⟨C,hC,hreg⟩ := weak_regular hν (by norm_num : (0:ℝ) ≤ 23/8)
    (by norm_num) (by norm_num : (0:ℝ) < 1/8) (p := 5/6) (by norm_num)
  obtain ⟨a,ha,hg⟩ := axial_lower hν
  obtain ⟨d,hd,h⟩ := two hν (by norm_num : (0:ℝ) ≤ 23/8) (by norm_num) hC ha
  obtain ⟨M,hM,hm⟩ := approximate hν (by norm_num : (0:ℝ) ≤ 23/8) (by norm_num)
    (by positivity : 0 < d/4)
  refine ⟨M,d/2,hM,half_pos hd,?_⟩
  filter_upwards [eventually_ge_atTop 3] with n hn hr hs
  have hl := h n (by omega) (hreg n hr hs) (by rw [boxDensity_dyadic]; exact hg n hn hr)
  intro Ω p u P B Z hv hp hq hP hB hZ hu ht h₁ h₂ h₃ h₄ h₅
  refine combine hν hd (duration_pos hν (23/8) n) h₁ h₃ ?_ ?_
  · exact fun y hy => lifted_lower hν hl y.val h₄ h₅ (hu y hy) (ht y hy)
  · exact fun a ha => hm hv hp hq (hP ((points_in P).mpr ha)) hB hZ h₂

theorem uniform (hν : IsFreeBoundaryState betaChi ν) :
    ∃ (M V : ℕ) (c : ℝ), 9 ≤ M ∧ 0 < c ∧ c ≤ 1 ∧
      ∀ K A : ℝ, (M : ℝ) + 1 ≤ K → 0 ≤ A →
        ∀ᶠ k₀ : ℕ in atTop, Bound ν M V k₀ c K A :=
  trial hν (probe hν)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.Slice
