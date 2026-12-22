module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Relative.Probe.Combine
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Relative.Probe.Truncate
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold.Record

/-! Summed probe inequality of the forward-box argument at qualifying scales. The enlargement and the lower constant are independent of the current scale, the remaining radii and the previous screens. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Relative.Probe

open Filter MeasureTheory Bridge Threshold
open Bridge.Prediction Bridge.Marked
open scoped ENNReal Topology
variable {ν : ProbabilityMeasure (SpinConfiguration 2)}
  {Λ : Finset Site} {o : Site} {R r : ℕ} {a b : ↥Λ} {T Y : Finset ↥Λ}
  {m α : ℝ} {q : ↥Λ → ℝ}
local notation "G" => freeGraph betaChi_pos.le Λ
open StatisticalMechanics.PhaseDiagram.Pressure (box_mem_iff)
open Critical (slidingConstant slidingConstant_pos)
variable {i L : ℕ} {ρ C ε : ℝ} {x y : Site} {D U V S : Finset Site}
open Qualification Budget
open Critical (Spacing)
variable {F : Spacing → SpinConfiguration 2 → Field 2} {κ : ℝ}

def Lower (ν : ProbabilityMeasure (SpinConfiguration 2)) (ρ : ℝ) (i L : ℕ) (c : ℝ) : Prop :=
  ∀ {Λ : Finset Site} {q : ↥Λ → ℝ} {o : Site} {P B Y : Finset ↥Λ},
    region o (L*2^i) ⊆ Λ → 0 ≤ q → (∀ z : ↥Λ, z.val ∈ region o (L*2^i) → q z = 1) →
    points P ⊆ region o (8*2^i) → points B ⊆ region o (8*2^i) → points Y ⊆ region o (8*2^i) →
    (∀ y ∈ Y, ∀ a ∈ P, a.val-y.val ∈ box (8*2^i)) →
    (∀ y ∈ Y, ∀ b ∈ B, b.val-y.val ∈ box (8*2^i)) →
    P.card ≤ (2^i)^3 → B.card ≤ (2^i)^3 → Y.card = (2^i)^3 →
    ((↑(2^i:ℕ):ℝ)^3)/4 ≤ P.card → ((↑(2^i:ℕ):ℝ)^3)/4 ≤ B.card →
      c * ((↑(2^i:ℕ):ℝ)^3) * boxSum ν (2^i) * duration ν ρ i ≤
        ∑ y ∈ Y, ∑ a ∈ P, ∑ b ∈ B, pairResponse (freeGraph betaChi_pos.le Λ) q a b y

theorem lower (hν : IsFreeBoundaryState betaChi ν)
    (hF : IsNormalized ν F) (hW : VanishingFourth ν F)
    (hρ : 0 ≤ ρ) (hρ' : ρ < 3) (hC : 1 ≤ C) (hκ : 0 < κ) :
    ∃ (L : ℕ) (c : ℝ), 16 ≤ L ∧ 0 < c ∧ ∀ᶠ i : ℕ in atTop,
      Charge.Regular (amplitude ν) (-ρ) C (2^i) →
      κ * boxDensity ν (2^i) ≤ axial ν (2^i) → Lower ν ρ i L c := by
  obtain ⟨d,hd,h⟩ := full hν hF hW hρ hρ' hC hκ
  obtain ⟨M,hM,hm⟩ := approximate hν hρ hρ' (by positivity : 0 < d/4)
  refine ⟨M,d/2,hM,half_pos hd,?_⟩
  filter_upwards [h] with n hn
  intro hreg hg Ω p u P B Z hv hp hq hP hB hZ hu ht h₁ h₂ h₃ h₄ h₅
  refine combine hν hd (duration_pos hν ρ n) h₁ h₃ ?_ ?_
  · exact fun y hy => lifted_lower hν (hn hreg hg) y.val h₄ h₅ (hu y hy) (ht y hy)
  · exact fun a ha => hm hv hp hq (hP ((points_in P).mpr ha)) hB hZ h₂

theorem record (hν : IsFreeBoundaryState betaChi ν)
    (hF : IsNormalized ν F) (hW : VanishingFourth ν F)
    (hρ : 11/4 < ρ) (hρ' : ρ < 3) :
    ∃ (L : ℕ) (c : ℝ), 16 ≤ L ∧ 0 < c ∧ ∀ᶠ i : ℕ in atTop,
      IsRecord (dyadicLog (boxSum ν)) (5/6) i → Lower ν ρ i L c := by
  have hp : 0 ≤ ρ := by linarith only [hρ]
  obtain ⟨P,hP⟩ := Arm.exists_visit
  obtain ⟨M,_,hm⟩ := (Qualification.free hν hP hp hρ').2 (arm_steps hν hP hF hW)
    (5/6) (by norm_num) (by linarith only [hρ])
  obtain ⟨j,hj,hj'⟩ := ((frequently_record hν
    (by norm_num : (5:ℝ)/6 < 1)).and_eventually hm).exists
  obtain ⟨a,ha,hg⟩ := axial_lower hν
  obtain ⟨B,b,hB,hb,hl⟩ := lower hν hF hW hp hρ' (one_le_constant hν (hj' hj)) ha
  refine ⟨B,b,hB,hb,?_⟩
  filter_upwards [hl,hm,eventually_ge_atTop 3] with n hn ht hn'
  exact fun hr => hn (ht hr) (by rw [boxDensity_dyadic]; exact hg n hn' hr)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Relative.Probe
end
