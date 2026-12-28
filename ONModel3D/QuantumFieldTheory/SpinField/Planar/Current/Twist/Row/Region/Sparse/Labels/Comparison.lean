module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Region.Sparse.Compare
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Region.Sparse.Labels.Delay

/-! The price of the two history comparisons is independent of the
length of the dyadic interval. Only the number of unused scales at
its ends needs to grow with that length. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Region.Sparse

open Filter NonGaussian StatisticalMechanics.PhaseDiagram
open Scaling.Thermal.Length (X in_band)
open Scaling.Thermal.Length.Marked (Wide)
open Scaling.Thermal.Length.Marked.Series (ratio)
open NonGaussian.Qualification (amplitude)

variable {l : ℕ} {δ a α H ρ C F : ℝ}

open StatisticalMechanics.PhaseDiagram.Threshold (Side)
open Scaling.Thermal.Length.Weak (level)

theorem dyadic_pair {d i j : ℕ} (hd : 10 ≤ d) (hij : i+d=j) :
    1 ≤ 2^i ∧ 12*2^i ≤ 2^j ∧ 2^i ∣ 2^j ∧ 2^j ≤ 2^d * 2^i := by
  have hd' : 12 ≤ 2^d := (by decide : 12 ≤ 2^(10:ℕ)).trans (Nat.pow_le_pow_right (by decide) hd)
  subst j
  rw [pow_add, Nat.mul_comm (2^i)]
  exact ⟨one_le_pow₀ one_le_two, Nat.mul_le_mul_right _ hd', dvd_mul_left .., le_rfl⟩

/-- A physical comparison for a divisor of the larger radius
specializes to any prescribed dyadic separation. -/
theorem LabelsAt.of_periodic
    (h : ∀ ξ > (0 : ℝ), ∃ ε > (0 : ℝ), ∃ L₀ : ℕ, 128 ≤ L₀ ∧ ∀ L ≥ L₀,
      ∃ K : ℕ → ℝ, (∀ k, 0 < K k) ∧ ∀ k j r s l b : ℕ,
        4 ≤ l → l < L → L * 2^j ≤ s →
        1 ≤ r → 12*r ≤ 2^j → r ∣ 2^j → 2^j ≤ 2^k * r →
        Charge.Regular (amplitude (XY.freeState betaChi)) (-ρ) F r →
        Charge.Regular (amplitude (XY.freeState betaChi)) (-ρ) F (2^j) →
        amplitude (XY.freeState betaChi) (2^j) / level betaChi (2^j)^2 ≤
          ε * (amplitude (XY.freeState betaChi) r / level betaChi r^2) →
        ∀ᶠ P : Side in atTop, Labels P ξ (K k) s (2^j) l L b) :
    LabelsAt ρ F := by
  intro ξ hξ
  obtain ⟨ε,hε,L₀,_,hL₀⟩ := h ξ hξ
  refine ⟨ε,hε,?_⟩
  filter_upwards [eventually_ge_atTop L₀] with L hL
  obtain ⟨K,hK,hk⟩ := hL₀ L hL
  refine ⟨K,hK,?_⟩
  intro d i j s l b hd hij hl hll hs
  obtain ⟨hi,hgap,hdiv,hpow⟩ := dyadic_pair hd hij
  exact hk d j (2^i) s l b hl hll hs hi hgap hdiv hpow

theorem LabelsAt.simultaneous (hp : LabelsAt ρ F) (hl : 4 ≤ l)
    (ha : 0 < a) (hδ : 12*a ≤ δ) (hα : 0 ≤ α) (hH : 0 < H) (hF : 1 ≤ F)
    (ht : ∀ᶠ i : ℕ in atTop, Charge.Regular (X betaChi) (1+α) H (2^i) →
      Charge.Regular (amplitude (XY.freeState betaChi)) (-ρ) F (2^i)) :
    ∃ C : ℝ, 1 ≤ C ∧ ∃ L : ℕ → ℕ, ∀ᶠ s in atTop, Record l s δ →
      ∀ d i j : ℕ, 10 ≤ d → i+d=j → L d ≤ i → j+L d ≤ Nat.log 2 s →
        ((Nat.log 2 s - j : ℕ) : ℝ) ≤ a * (Nat.log 2 s : ℝ) →
        Charge.Regular (X betaChi) (1+α) H (2^i) →
        Charge.Regular (X betaChi) (1+α) H (2^j) →
        Wide α ρ C critical i j := by
  obtain ⟨T,hT⟩ := eventually_atTop.mp ht
  obtain ⟨ε,hε,m,hm⟩ := hp.lower hl ha hδ hα hH
  refine ⟨max (max H F) ε⁻¹,hF.trans ((le_max_right ..).trans (le_max_left ..)),
    fun d => max T (m d),?_⟩
  filter_upwards [hm] with s hs hr d i j hd hij hi hj hgap hi' hj'
  have hu := hT i (by omega) hi'
  have hv := hT j (by omega) hj'
  exact wide_of_lower hε (by omega) hi' hj' hu hv
    (hs hr d i j hd hij (by omega) (by omega) hgap hj' hu hv).le

theorem compared_of_labels (hp : LabelsAt ρ F) (hl : 4 ≤ l)
    (ha : 0 < a) (hδ : 12*a ≤ δ) (hα : 0 ≤ α) (hH : 0 < H) (hF : 1 ≤ F)
    (ht : ∀ᶠ i : ℕ in atTop, Charge.Regular (X betaChi) (1+α) H (2^i) →
      Charge.Regular (amplitude (XY.freeState betaChi)) (-ρ) F (2^i)) :
    ∃ C : ℝ, 1 ≤ C ∧ Compared l δ a α H ρ C := by
  obtain ⟨C,hC,L,h⟩ := hp.simultaneous hl ha hδ hα hH hF ht
  exact ⟨C,hC,fun d hd => ⟨L d,h.mono fun _ hs hr i j => hs hr d i j hd⟩⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Region.Sparse
