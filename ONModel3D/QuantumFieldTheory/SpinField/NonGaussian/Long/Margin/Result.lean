module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Margin.Guard
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Margin.Scale
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Local
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Harm

/-! Bound the magnetic and residence losses and the loss of the two chain mass after a complete bridge, uniformly in its initial vertex and in the intact incoming environment. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Margin

open Filter MeasureTheory Threshold Bridge
open Bridge.Prediction (observedSites mem_observedSites region mem_region)
open Bridge.Chain (flat mag probe harm family)
open Bridge.Chain.Projection (shortage)
open Relative (points duration duration_pos)
open Relative.Probe (frame frame_span lifted_points frame_outside frame_inside points_in points_total)
open Critical (Spacing)
open StatisticalMechanics.PhaseDiagram (spinTwoPoint)
open StatisticalMechanics.PhaseDiagram.XY (freeState freeLaw)
open scoped Topology ENNReal Classical

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {F : Spacing → SpinConfiguration 2 → Field 2} {Λ : Finset Site}
    {q : ↥Λ → ℝ} {D Y : Finset ↥Λ} {a b : ↥Λ} {o z x y : Site}
    {i j d k n L R : ℕ} {ρ c C γ : ℝ}
local notation "G" => freeGraph betaChi_pos.le Λ

open Bridge.Prediction (Shrink)
open Critical (slidingConstant slidingConstant_pos pointDecayConstant pointDecayConstant_pos)
open Height.Local (outerRecord Intact)
variable {B m : ℕ}
local notation "D₀" => observedSites Λ (frame o i)

def Estimate (ν : ProbabilityMeasure (SpinConfiguration 2)) (ρ γ C : ℝ)
    (d i : ℕ) (o : Site) (Λ : Finset Site) : Prop :=
  let g := freeGraph betaChi_pos.le Λ
  let S := observedSites Λ (frame o i)
  ∀ q : ↥Λ → ℝ, Intact q o (2^d*2^i) → ∀ a : ↥Λ,
    Chain.outer g q a S (harm g S S (duration ν ρ i)) ≤
      C*(2:ℝ)^(-γ*d) * (bulk ν i * Chain.row g q a S)

theorem price_after_on {P : ℕ → Prop} (hν : IsFreeBoundaryState betaChi ν)
    (hq : Long.Profile.Quiet ν P) (hρ : 0 ≤ ρ) (hu : ρ < 3) (hg : γ < 1) :
    ∃ (C : ℝ) (b : ℕ), 0 < C ∧ ∀ d > b,
      ∀ᶠ i : ℕ in atTop, P i → outerRecord ν i → ∀ o : Site,
        ∀ᶠ Λ : Finset Site in atTop, Estimate ν ρ γ C d i o Λ := by
  obtain ⟨B,hB⟩ := Prediction.shrink hν
  obtain ⟨b,hb⟩ := quiet_on hν hq hB
  obtain ⟨k,hk⟩ := order hg
  obtain ⟨C,hC,hm⟩ := Chain.window_moment hν hρ hu 5 (k+1)
  have hc := ceiling_pos
  refine ⟨(100+2*C)*ceiling*(2:ℝ)^b,b,by positivity,fun d hd => ?_⟩
  obtain ⟨hδ,h⟩ := hb d hd
  obtain ⟨ht,hn⟩ := hk d b
  filter_upwards [h] with v hv hP hr y
  filter_upwards [hv hP hr y,eventually_ge_atTop ({0} : Finset Site)] with Ω hΩ hz
  dsimp only [Estimate]
  intro q hq a
  have h₀ : (0 : Site) ∈ Ω := hz (Finset.mem_singleton_self _)
  obtain ⟨he,hp⟩ := hq.frame hB hν hδ
  have hD := lifted_points he
  have h₁ := hm h₀ (by exact zero_le_one) le_rfl (one_pristine hp hq.upper) hD le_rfl
  have h₂ := hm h₀ hq.nonneg hq.upper hp hD le_rfl
  have hy := (hΩ q hq).harmed le_rfl (duration_pos hν ρ v) ht hn hC.le h₁ h₂ a
  rw [mul_assoc ((100+2*C)*cutoff γ d)] at hy
  apply adjust hd hC.le _ hy
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mag_upper hν he le_rfl) (Chain.row_nonneg ..)

theorem price_after (hν : IsFreeBoundaryState betaChi ν) (hF : IsNormalized ν F)
    (hW : VanishingFourth ν F) (hρ : 0 ≤ ρ) (hu : ρ < 3) (hg : γ < 1) :
    ∃ (C : ℝ) (b : ℕ), 0 < C ∧ ∀ d > b,
      ∀ᶠ i : ℕ in atTop, outerRecord ν i → ∀ o : Site,
        ∀ᶠ Λ : Finset Site in atTop, Estimate ν ρ γ C d i o Λ := by
  obtain ⟨C,b,hC,hb⟩ := price_after_on hν
    (Long.Profile.Quiet.of_vanishing hν hF hW (fun _ => True)) hρ hu hg
  exact ⟨C,b,hC,fun d hd => (hb d hd).mono fun _ h => h trivial⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Margin
end
