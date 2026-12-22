module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Relative.Finite.Interior
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Relative.Moment

/-! The near-cell moments are the integrated terminal readings of
the actual words with both endpoints and marks in the given cell. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Relative

open MeasureTheory Bridge Bridge.Arm Bridge.Occupation Weak
open StatisticalMechanics.PhaseDiagram XY
open scoped ENNReal
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold (betaChi_pos)
variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {Λ : Finset Site} {q : ↥Λ → ℝ}
    {D : Finset ↥Λ} {x y z : Site}

local notation "G" => freeGraph betaChi_pos.le Λ

open Filter
variable {a b : ↥Λ} {ρ : ℝ} {Y T : Finset ↥Λ}

theorem spent_points (h0 : (0:Site) ∈ Λ) (D : Finset ↥Λ) {h : History ↥Λ}
    (h₀ : 0 ≤ h 0) (h₁ : h 0 ≤ 1) :
    (clock (retract h0)).spent (points D) h = Marked.stay D (h 0) := by
  simp only [Clock.spent,clock,time_eq h₀ h₁]
  exact points_sum h0 D (fun x => 1-h 0 x)

theorem total_power (hq : 0 ≤ q) (hu : q ≤ 1) (h0 : (0:Site) ∈ Λ)
    (a b : ↥Λ) (D : Finset ↥Λ) (k : ℕ) :
    Marked.total G q a b (fun r => ENNReal.ofReal (Marked.stay D r ^ k)) =
      ENNReal.ofReal ((clock (retract h0)).power (Marked.law G q a b) (points D) k) := by
  let _ := Marked.law_finite G a b hq
  rw [Marked.law_total _ _ _ _ (by unfold Marked.stay; fun_prop),Clock.power,
    ofReal_integral_eq_lintegral_ofReal ((clock (retract h0)).integrable_power _ _ _)
      (Eventually.of_forall fun s => pow_nonneg (Clock.nonneg _ _ s) _)]
  apply lintegral_congr_ae
  filter_upwards [Marked.law_bound G a b hq] with h hh
  rw [spent_points h0 _ hh.1 (hh.2.trans hu)]

theorem row_points (hq : 0 ≤ q) (hu : q ≤ 1) (h0 : (0:Site) ∈ Λ)
    (a : ↥Λ) (D : Finset ↥Λ) (k : ℕ) :
    ∑ b ∈ D, Marked.total G q a b (fun r => ENNReal.ofReal (Marked.stay D r ^ k)) =
      ENNReal.ofReal (row (clock (retract h0)) (family G q a (retract h0)) (points D) k) := by
  rw [row,ENNReal.ofReal_sum_of_nonneg (fun _ _ => Clock.power_nonneg ..)]
  simp_rw [total_power hq hu h0]
  exact (points_sum h0 D (fun b => ENNReal.ofReal
    ((clock (retract h0)).power (Marked.law G q a b) (points D) k))).symm

theorem near (hν : IsFreeBoundaryState betaChi ν) (hρ : 0 ≤ ρ) (hρ' : ρ < 3) (k : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {Λ : Finset Site} {q : ↥Λ → ℝ} {D : Finset ↥Λ} {o i},
    (0:Site) ∈ Λ → 0 ≤ q → q ≤ 1 → Pristine ν q D → points D = block o i → ∀ a : ↥Λ,
      ∑ b ∈ D, Marked.total (freeGraph betaChi_pos.le Λ) q a b
        (fun r => ENNReal.ofReal (Marked.stay D r ^ k)) ≤
        ENNReal.ofReal (C * duration ν ρ i ^ k *
          ∑ b ∈ D, response (freeGraph betaChi_pos.le Λ) q a b) := by
  obtain ⟨C,hC,hh⟩ := moments hν hρ hρ' k
  refine ⟨C,hC,?_⟩
  intro Λ q D o i h0 hq hu h he a
  let _ : ∀ t, IsFiniteMeasure (family (freeGraph betaChi_pos.le Λ) q a (retract h0) t) :=
    fun t => Marked.law_finite _ _ _ hq
  rw [row_points hq hu h0,← mass_points hq h0,he]
  exact ENNReal.ofReal_le_ofReal (hh (h.flow hq hu h0 a) (h.interior hν hu h0)
    (by rw [he]))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Relative
end
