module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Exposure
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.NearLeg.Window.First

/-! Control the finite occupation integral by the numerator in the
moving infinite free state. Its normalization uses a shell bound
and does not require a lower bound in the finite region. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Ratio.Window

open Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram XY
open NonGaussian NonGaussian.NearLeg Bridge Bridge.Arm Bridge.Occupation
open Dipole.Label (Far)

variable {β : ℝ} (hβ : 0 ≤ β) {Λ S : Finset Site} {m l L R : ℕ} {ρ B H K Z U : ℝ}

local notation "g" => freeGraph hβ Λ
local notation "σ" => XY.freeLaw β Λ
local notation "ν" => XY.freeState β

private theorem odd_upper (a b : ↥Λ) (t : Fin m → ↥Λ)
    (hm : Odd m) (ht : ∀ i, (t i).val ∈ S) (hl : Pairwise fun i j => Far l (t i).val (t j).val)
    (hb : 0 ≤ B) (h : SeparatedCharge ν a.val b.val S m l B) :
    (∫ u, ∏ i, time (t i) u ∂Occupation.law g a b) ≤ B := by
  have ho : Odd (List.ofFn t).length := by rwa [List.length_ofFn]
  suffices (∫ u, ((List.ofFn t).map fun x => time x u).prod ∂Occupation.law g a b) ≤ B by
    simpa only [List.map_ofFn,List.prod_ofFn,Function.comp_apply] using this
  refine odd _ a b _ ho hb fun X Y hp he => (Return.free_charge hβ _).trans ?_
  rw [map_mul,map_pow,map_div,relabel_labels,relabel_labels,map_mul,relabel_evaluation,
    relabel_evaluation]
  have hv := hp.map Subtype.val
  rw [List.map_append,List.map_ofFn] at hv
  refine h _ _ ?_ ?_ ?_ ?_
  · have hn := hp.length_eq
    rw [List.length_append,List.length_ofFn] at hn
    simpa only [List.length_map] using hn.symm
  · simpa only [List.length_map] using he
  · intro z hz
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp (hv.mem_iff.mpr hz)
    exact ht i
  · exact hv.pairwise (List.pairwise_ofFn.mpr fun _ _ hij => hl hij.ne) (fun h => h.symm)

private theorem total_le
    (a b : ↥Λ) (ha : a.val = 0) :
    (Occupation.law g a b).real Set.univ ≤ twoPoint ν b.val := by
  rw [Occupation.total_real,response_one]
  refine (Return.free_charge hβ _).trans_eq ?_
  rw [map_div,relabel_evaluation,relabel_evaluation,ha]
  exact (freeState_dipole hβ 0 b.val).trans (by rw [sub_zero]; rfl)

include hβ in
theorem finite_first (s : Scale m ρ L K)
    (a b : ↥Λ) (ha : a.val = 0) (hΛ : S ⊆ Λ) (hR : 0 < R) (hs : S ⊆ box R)
    (hm : Odd m) (hH : 0 < H) (hu : 0 < U) (hz : 0 < Z)
    (h₁ : 1 ≤ Z * ((R:ℝ)^ρ * U)^m) (hb : twoPoint ν b.val ≤ H)
    (hd : ∀ l : ℕ, 1 ≤ l → l ≤ R → SeparatedCharge ν 0 b.val S m l
      (Z * ((R:ℝ)^ρ * U)^m * ((l:ℝ)^(-ρ))^m * H)) :
    ∑ x ∈ S, visitMoment σ x b.val ≤
      2 * (1 + K * (L:ℝ)^((3-ρ)*m)) * (Z^(1/(m:ℝ)) * ((R:ℝ)^3 * U)) * H := by
  let μ := Occupation.law g a b
  let P := ENNReal.ofReal H⁻¹ • μ
  have : IsFiniteMeasure P := by
    constructor
    rw [show P = ENNReal.ofReal H⁻¹ • μ from rfl,smul_apply,smul_eq_mul]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top μ _)
  have read (f : History ↥Λ → ℝ) : (∫ u, f u ∂P) = (∫ u, f u ∂μ) / H := by
    rw [show P = ENNReal.ofReal H⁻¹ • μ from rfl,integral_smul_measure,
      ENNReal.toReal_ofReal (inv_nonneg.mpr hH.le),smul_eq_mul,div_eq_mul_inv,mul_comm]
  have hh : P.real Set.univ ≤ 1 := by
    have ht := read (fun _ => 1)
    rw [integral_const,integral_const,smul_eq_mul,smul_eq_mul,mul_one,mul_one] at ht
    rw [ht,div_le_iff₀ hH,one_mul]
    exact (total_le hβ a b ha).trans hb
  let j := retract (Λ := Λ) (show (0:Site) ∈ Λ from ha ▸ a.property)
  have hj (x) (hx : x ∈ S) : (j x).val = x := retract_val _ (hΛ hx)
  let w := fun x => time (j x)
  have hl : MarkedLaw P w S m R ρ (Z * ((R:ℝ)^ρ * U)^m) := by
    refine ⟨fun x _ => time_measurable _,fun x _ => time_bound _,?_,?_⟩
    · intro x _
      refine le_trans (integral_mono_of_nonneg
        (Eventually.of_forall fun u => pow_nonneg (time_bound (j x) u).1 m)
        (integrable_const (1:ℝ))
        (Eventually.of_forall fun u => pow_le_one₀ (time_bound (j x) u).1
          (time_bound (j x) u).2)) ?_
      rw [integral_const,smul_eq_mul,mul_one]
      exact hh.trans h₁
    · intro l h₀ h₂ t ht hp
      have hv (i) : (j (t i)).val = t i := hj _ (ht i)
      have ht' (i) : (j (t i)).val ∈ S := (hv i).symm ▸ ht i
      have hd' : Pairwise fun i k => Dipole.Label.Far l (j (t i)).val (j (t k)).val := by
        intro i k h
        rw [hv,hv]
        exact hp h
      rw [read,div_le_iff₀ hH]
      refine odd_upper hβ a b (fun i => j (t i)) hm ht' hd' (by positivity) ?_
      rw [ha]; exact hd _ h₀ h₂
  have hi (x) : Integrable (w x) P :=
    (integrable_const (1:ℝ)).mono' (time_measurable _).aestronglyMeasurable
      (Eventually.of_forall fun u => by
        rw [Real.norm_of_nonneg (time_bound _ _).1]; exact (time_bound _ _).2)
  have ht := s.first (by obtain ⟨k,hk⟩ := hm; omega) hR hs hu hz hl hh
  rw [integral_finsetSum S (fun x _ => hi x)] at ht
  have he (x) (hx : x ∈ S) : (∫ u, w x u ∂P) = visitMoment σ x b.val / 2 / H := by
    rw [read,Occupation.first,freeGraph_visitMoment hβ a b (j x) ha,hj _ hx]
  rw [Finset.sum_congr rfl he,← Finset.sum_div,← Finset.sum_div,div_le_iff₀ hH] at ht
  linarith only [ht]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Ratio.Window
