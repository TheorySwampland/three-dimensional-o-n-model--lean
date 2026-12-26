module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Matrix.Applied
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Slice.Roof

/-! Summing the cover with its extra cuts and absorbing every fixed power by the cap. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Joint.Control

open MeasureTheory Finset Matrix Ladder Endpoint Report


open Schatten (norm Below)
open Ladder.Insert (Pick)
open Ladder.Walk (Entry)
open scoped Classical

variable {K J R L d u r m : ℕ} {s w A v : ℝ} {p : ℤ}

variable {N : ℕ+} {i j : Fin N} {ν : ProbabilityMeasure (SpinConfiguration N)}
    {P : Protocol ↥(slab s w R) K} {ι : Type} {𝒯 : Test i j ν R L J A P ι}
    {g : ℕ → Record K → SpinConfiguration N → ℝ}

namespace Setup

variable {E : Setup 𝒯 g m v}

theorem sum_order (E : Setup 𝒯 g m v) [Fintype ι]
    {d₀ cost : ℝ} (hc : Cover 𝒯 d₀ cost) (step : ↥(slab s w R) × Fin m ≃ Fin K)
    (f : ℕ → ℝ) (hf : ∀ r, 0 ≤ f r) :
    (∑ a : Index 𝒯 m, f (𝒯.order a.1)) ≤
      ∑ r ∈ Icc L J, (r:ℝ)^(d₀+(3*A+12)) * f r := by
  rw [Fintype.sum_sigma,← sum_fiberwise_of_maps_to (t := Icc L J) (g := 𝒯.order)
    (fun x _ => mem_Icc.mpr (𝒯.range x))]
  refine sum_le_sum fun r hr => ?_
  obtain ⟨hl,hu⟩ := mem_Icc.mp hr
  have h₀ := (by decide : 2 ≤ 10).trans (E.first.trans hl)
  have hr₀ : 0 < (r:ℝ) := by exact_mod_cast (show 0 < r by omega)
  rw [Real.rpow_add hr₀,mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (hc.count r hl hu)
    (mul_nonneg (by positivity) (hf r)))
  rw [← nsmul_eq_mul,← sum_const]
  refine sum_le_sum fun b hb => ?_
  have he := (mem_filter.mp hb).2
  have h₁ := Slice.cut_count P.site E.radius (zero_le_one.trans E.high) E.last E.many
    (Slice.card_protocol step) h₀
  simp only [mesh,sum_const,card_univ,nsmul_eq_mul,Slice.Mesh.Index,Fintype.card_coe,he]
  exact mul_le_mul_of_nonneg_right h₁ (hf r)

end Setup

open Filter
open Cap.Trial

theorem small_order (D F : ℝ) : ∀ᶠ r : ℕ in atTop,
    ∀ {v δ : ℝ}, (r:ℝ)^(-0.03:ℝ) ≤ v → 0 < δ → δ ≤ 1/1000 →
      Paid D δ v r ((r:ℝ)^(-F)) := by
  filter_upwards [eventually_ge_atTop 1,Slice.roof_order D (2*F),pay_eventually 0,
    tendsto_natCast_atTop_atTop.eventually_ge_atTop (F/0.03)]
    with r hr h₁ h₂ h₃ v δ hv hδ hδ'
  have hr₁ : 1 ≤ (r:ℝ) := by exact_mod_cast hr
  have hr₀ : 0 < (r:ℝ) := zero_lt_one.trans_le hr₁
  have hv₀ := (Real.rpow_pos_of_pos hr₀ _).trans_le hv
  refine ⟨by positivity,?_,fun I z hz hz' => ?_⟩
  · specialize h₂ v hv
    simp only [pow_zero,one_pow,one_mul,mul_one] at h₂
    have h₄ := pieceSize_ge hr (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n := r))
    have h₅ : 0 ≤ 8 * Cap.normalize r v := by unfold Cap.normalize; positivity
    refine (mul_le_mul_of_nonneg_left (by linarith [baseSize_nonneg r] : baseSize r ≤
      2 * pieceSize r (2^r)) h₅).trans (h₂.trans ?_)
    norm_num at h₃
    exact Real.rpow_le_rpow_of_exponent_le hr₁ (by linarith)
  · refine Real.sqrt_le_iff.mpr ⟨mul_nonneg (by positivity) (Real.rpow_nonneg I.size_pos.le _),
      (h₁ I z hz.le hz' δ hδ hδ').trans_eq ?_⟩
    rw [mul_pow,← Real.rpow_mul_natCast hr₀.le,← Real.rpow_mul_natCast I.size_pos.le]
    push_cast
    congr 2 <;> ring

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Joint.Control
end
