module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Calm.Settle
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Calm.Quiet
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Qualification.Free
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold.Outer

/-! The estimate for chosen sets at arrival states, for a local terminal window and any start whose
leg to the panel is bounded. The units come from the regular amplitude at selected scales. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Calm

open MeasureTheory Filter
open Bridge Bridge.Chain Bridge.Chain.Marks Bridge.Chain.Adaptive
open Budget (dyadicLog IsRecord)
open Critical (pointDecayConstant)
open Height.Wave (Space)
open State (Window Arrival place)
open Relative (Pristine)
open Qualification (amplitude amplitude_pos)
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold (axial axial_pos axial_lower)
open _root_.QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Order
open scoped ENNReal Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {M : ℕ} {ρ p A η : ℝ}
  {F : Critical.Spacing → SpinConfiguration 2 → Field 2}

/-- The units of the selected scales. -/
theorem exists_record (hν : IsFreeBoundaryState betaChi ν) (hF : IsNormalized ν F)
    (hW : VanishingFourth ν F) (hη : 0 ≤ η) : ∃ p A : ℝ, 0 ≤ p ∧ p < 3 ∧ 0 ≤ A ∧
      ∀ᶠ v : ℕ in atTop, Long.Profile.Selected ν η v →
        Record ν p A v ∧ 3 ≤ v ∧ IsRecord (dyadicLog (boxSum ν)) (5/6) v := by
  obtain ⟨P,hP⟩ := Bridge.Arm.exists_visit
  obtain ⟨C,hC,hc⟩ := (Qualification.free hν hP (ρ := 11/4) (by norm_num) (by norm_num)).2
    (Threshold.arm_steps hν hP hF hW) (1+η) (by linarith) (by linarith)
  obtain ⟨c,hc₀,hlow⟩ := axial_lower hν
  let A := max (max 1 C) (max c⁻¹ pointDecayConstant)
  have h₁ : 1 ≤ A := (le_max_left _ _).trans (le_max_left _ _)
  have h₂ : C ≤ A := (le_max_right _ _).trans (le_max_left _ _)
  have h₃ : c⁻¹ ≤ A := (le_max_left _ _).trans (le_max_right _ _)
  have h₄ : pointDecayConstant ≤ A := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨11/4,A,by norm_num,by norm_num,by linarith,?_⟩
  filter_upwards [hc,eventually_ge_atTop 3] with v hv h3 hs
  have hr := hs.weak hη
  refine ⟨⟨h₁,fun j t ht => ?_,fun j t ht => ?_,fun j => ?_⟩,h3,hr⟩
  · have hb := (amplitude_pos hν (2^v)).le
    refine (width_ratio (hv hs) (by omega : j ≤ v)).trans ?_
    rw [show (2:ℝ)^v/2^j = 2^t by rw [← ht,pow_add]; field_simp]
    gcongr
  · have hg := (axial_pos hν (2^v)).le
    refine (density_ratio hν (by omega : j ≤ v)).trans ?_
    rw [show (2:ℝ)^v/2^j = 2^t by rw [← ht,pow_add]; field_simp]
    calc _ ≤ ((2:ℝ)^t)^3 * (c⁻¹ * axial ν (2^v)) :=
          mul_le_mul_of_nonneg_left (density_top hc₀ (hlow v h3 hr)) (by positivity)
      _ ≤ ((2:ℝ)^t)^3 * (A * axial ν (2^v)) := by gcongr
      _ = _ := by ring
  · exact (axial_density hν j).trans (mul_le_mul_of_nonneg_right h₄
      (Threshold.boxDensity_pos hν (by positivity)).le)

theorem inflow_load (S : Arrival) (v : ℕ) (σ : ↥S.box → ℝ≥0∞) :
    inflow S v σ = load S.graph σ [] (Adaptive.onPanel S v) S.q := by
  have h : load S.graph σ [] (Adaptive.onPanel S v) S.q =
      (∑ a, σ a * (leg S.graph (Adaptive.onPanel S v) a S.q * Z S.graph S.q)) / Z S.graph S.q := rfl
  rw [h,ENNReal.div_eq_inv_mul,Finset.mul_sum,inflow]
  refine Finset.sum_congr rfl fun a _ => ?_
  have hz : (Z S.graph S.q)⁻¹ * Z S.graph S.q = 1 := ENNReal.inv_mul_cancel (Z_pos _ _).ne' (Z_top _ _)
  rw [show (Z S.graph S.q)⁻¹ * (σ a * (leg S.graph (Adaptive.onPanel S v) a S.q * Z S.graph S.q)) =
    σ a * leg S.graph (Adaptive.onPanel S v) a S.q * ((Z S.graph S.q)⁻¹ * Z S.graph S.q) by ring,hz,mul_one,
    leg,← onSet_panel,onSet_sum,ENNReal.ofReal_sum_of_nonneg fun b _ => response_nonneg ..]

variable {v : ℕ → ℕ} {S : ℕ → Arrival} {𝒰 : Filter ℕ}

/-- The estimate for chosen sets, for a bounded inflow and a local terminal window. -/
theorem chosen_local (hν : IsFreeBoundaryState betaChi ν) (hF : IsNormalized ν F)
    (hW : VanishingFourth ν F) (hj : Harmonic.Limit.Joint ν η atTop v) (hη : 0 ≤ η) (hu : 𝒰 ≤ atTop)
    (hM : 16 ≤ M) (hρ : ρ < 16) (hS : ∀ i, (S i).Ready M (v i))
    (hpr : ∀ i, Pristine ν (S i).q ((S i).panel (v i)))
    {σ : ∀ i, (media hν v S (fun i => (hS i).intact.nonneg) i).I → ℝ≥0∞} {D : ℝ≥0∞} (hD : D ≠ ⊤)
    (hσ : ∀ᶠ i in 𝒰, inflow (S i) (v i) (σ i) ≤ D) {f : Space → ℝ} (hf : Window f ρ) :
    Chosen 𝒰 (media hν v S fun i => (hS i).intact.nonneg) ρ σ
      fun i => (media hν v S (fun i => (hS i).intact.nonneg) i).raw f := by
  intro l φ hl hφ ε hε
  obtain ⟨p,A,hp,hp',hA,hrec⟩ := exists_record (η := η) hν hF hW hη
  obtain ⟨B,hB,hb⟩ := Window.bounded hf
  let ε₀ := min ε 1
  have hε₀ : ε₀ ≠ 0 := (lt_min (pos_iff_ne_zero.mpr hε) one_pos).ne'
  have hε₁ : ε₀/2 ≠ 0 := (ENNReal.half_pos hε₀).ne'
  have hε₂ : ε₀/2 ≠ ⊤ := (ENNReal.div_lt_top (min_lt_of_right_lt ENNReal.one_lt_top).ne two_ne_zero).ne
  let e := ε₀/2/(D+1)
  have he : e ≠ 0 := ENNReal.div_ne_zero.mpr ⟨hε₁,by simp [hD]⟩
  have he' : e ≠ ⊤ := (ENNReal.div_lt_top hε₂ (by simp)).ne
  obtain ⟨C,v₀,hC,hc⟩ := settle (p := p) (A := A) (B₀ := B) hν hp hp' hM hρ hA hl hφ hB.le
    (ENNReal.toReal_pos he he')
  let δ := ε₀/2/(ENNReal.ofReal C+1)
  refine ⟨δ,ENNReal.div_ne_zero.mpr ⟨hε₁,by simp⟩,?_⟩
  filter_upwards [hu (hj.grows.eventually hrec),hu hj.selected,
    hu (hj.grows.eventually (eventually_ge_atTop v₀)),hσ] with i h₁ h₂ h₃ h₄ B' hB' hball hm
  obtain ⟨hr,h3,htop⟩ := h₁ h₂
  have hfit : Fit ν p A M (S i) (v i) := ⟨hS i,hpr i,hr,h3,htop⟩
  have h := hc (S i) (v i) hfit h₃ (σ i) ((media hν v S (fun i => (hS i).intact.nonneg) i).raw f)
    (raw_panel hρ hf hb) B' hB' fun r y hy => mem_ball.mpr (hball r y hy)
  refine h.trans ?_
  rw [ENNReal.ofReal_toReal he']
  have hc₁ {a b : ℝ≥0∞} (hb : b ≠ ⊤) : a/(b+1)*b ≤ a :=
    (mul_le_mul' le_rfl le_self_add).trans (ENNReal.div_mul_cancel (by simp) (by simp [hb])).le
  calc _ ≤ e*D + ENNReal.ofReal C*δ := add_le_add (mul_le_mul' le_rfl h₄) (mul_le_mul' le_rfl hm)
    _ ≤ ε₀/2 + ε₀/2 := by
      refine add_le_add (hc₁ hD) ?_
      rw [mul_comm]
      exact hc₁ ENNReal.ofReal_ne_top
    _ = ε₀ := ENNReal.add_halves _
    _ ≤ ε := min_le_left _ _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Calm
end
