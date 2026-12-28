module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Marked.Visit.Square
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Ratio.Mark.Witness
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Arrival.Window
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Diagonal.Volume.Timed
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Ratio.Window.First

/-! Move the clock window to the designated bridge endpoint.
Separated charges in the physical translated set control the moment
on the actual graph. Neither the graph nor its boundary is shifted. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Marked.Visit

open NonGaussian.Bridge StatisticalMechanics.PhaseDiagram
open Filter MeasureTheory XY
open NonGaussian NearLeg
open NonGaussian.Bridge.Occupation (time time_bound time_measurable SeparatedCharge)
open Current.Twist.Row.Label
open scoped ENNReal

variable {m L s : ℕ} {ρ K Z U H β : ℝ} {S Λ : Finset Site}

theorem shifted_second (hb : 0 ≤ β) (scl : NearLeg.Scale m ρ L K)
    (a b : ↥Λ) (o : Site) (P : Site → ↥Λ) (hP : ∀ x ∈ S, (P x).val = o + x)
    (hs : 0 < s) (hS : S ⊆ box s) (hm : Odd m) (hm' : 2 ≤ m)
    (hh : 0 < H) (hu : 0 < U) (hz : 0 < Z)
    (h₁ : 1 ≤ Z * ((s:ℝ)^ρ * U)^m)
    (hg : spinTwoPoint (freeState β) (b.val - a.val) ≤ H)
    (hd : ∀ l : ℕ, 1 ≤ l → l ≤ s → SeparatedCharge (freeState β) a.val b.val (S.image (o + ·)) m l
      (Z * ((s:ℝ)^ρ * U)^m * ((l:ℝ)^(-ρ))^m * H)) :
    second (freeGraph hb Λ) 1 S P b a ≤
      (1 + K * (L:ℝ)^((3-ρ)*m)) * (Z^(1/(m:ℝ)) * ((s:ℝ)^3 * U))^2 * H := by
  let μ := Occupation.law (freeGraph hb Λ) b a
  let Q := ENNReal.ofReal H⁻¹ • μ
  have : IsFiniteMeasure Q :=
    ⟨by rw [show Q = ENNReal.ofReal H⁻¹ • μ from rfl, smul_apply, smul_eq_mul]
        exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top μ _)⟩
  have read (f : History ↥Λ → ℝ) : (∫ t, f t ∂Q) = (∫ t, f t ∂μ) / H := by
    rw [show Q = ENNReal.ofReal H⁻¹ • μ from rfl, integral_smul_measure,
      ENNReal.toReal_ofReal (inv_nonneg.mpr hh.le), smul_eq_mul, div_eq_mul_inv, mul_comm]
  have hq : Q.real Set.univ ≤ 1 := by
    have ht := read (fun _ => 1)
    rw [integral_const, integral_const, smul_eq_mul, smul_eq_mul, mul_one, mul_one] at ht
    rw [ht, div_le_iff₀ hh, one_mul, show μ = Occupation.law (freeGraph hb Λ) b a from rfl,
      Occupation.total_real, response_comm _ _ b a]
    exact (Arrival.response_le hb le_rfl a b).trans hg
  let w (x : Site) := time (P x)
  have hl : MarkedLaw Q w S m s ρ (Z * ((s:ℝ)^ρ * U)^m) := by
    refine ⟨fun x _ => time_measurable _, fun x _ => time_bound _, ?_, ?_⟩
    · intro x _
      refine le_trans (integral_mono_of_nonneg
        (Eventually.of_forall fun t => pow_nonneg (time_bound (P x) t).1 m)
        (integrable_const (1:ℝ))
        (Eventually.of_forall fun t => pow_le_one₀ (time_bound (P x) t).1
          (time_bound (P x) t).2)) ?_
      rw [integral_const, smul_eq_mul, mul_one]
      exact hq.trans h₁
    · intro l h₀ h₂ t ht ht'
      have he (i) := hP (t i) (ht i)
      have hs' (i) : (P (t i)).val ∈ S.image (o + ·) :=
        Finset.mem_image.mpr ⟨t i, ht i, (he i).symm⟩
      have hp : Pairwise fun i j => Dipole.Label.Far l (P (t i)).val (P (t j)).val := by
        intro i j h
        rw [he i, he j, Dipole.Label.Far, dist_add_left]
        exact ht' h
      rw [read, div_le_iff₀ hh]
      refine Ratio.Window.odd_upper hb b a (fun i => P (t i)) hm hs' hp
        (by positivity) ?_
      intro X Y hm' hy hmem hfar
      rw [mul_comm (evaluation b.val) (evaluation a.val)]
      exact hd l h₀ h₂ X Y hm' hy hmem hfar
  have ht := Diagonal.second_law scl hm' hs hS hu hz hl hq
  rw [read, div_le_iff₀ hh] at ht
  rw [Diagonal.second_eq]
  exact ht

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Marked.Visit
