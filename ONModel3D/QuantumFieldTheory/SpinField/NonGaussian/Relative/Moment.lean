module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Relative.Grid.Separated

/-! All fixed natural moments in the near cell. These constants
depend on the model, the smoothing exponent and the moment order,
independently of the finite graph and the incoming endpoint. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Relative

open MeasureTheory Encounter NearLeg Threshold
open Charge.Tail (radius radius_sub radius_le)
open Dipole.Label (Far)

open Weak
variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {ρ : ℝ}

theorem moments (hν : IsFreeBoundaryState betaChi ν) (hρ : 0 ≤ ρ) (hρ' : ρ < 3)
    (k : ℕ) : ∃ C : ℝ, 1 ≤ C ∧
    ∀ {Ω : Type} [MeasurableSpace Ω] {F : Clock Ω} {μ : Site → Measure Ω}
      [∀ t, IsFiniteMeasure (μ t)] {J A w a}, Flow F μ J A w a → Interior ν J A →
      ∀ {o i}, block o i ⊆ A → row F μ (block o i) k ≤
        C * duration ν ρ i ^ k * mass μ (block o i) := by
  obtain ⟨m,hm,hm',hk,hg⟩ := exists_order hρ' k
  obtain ⟨n,hn,hn'⟩ := exists_stride (ρ := ρ) (m := m) (sub_pos.mpr hg)
  obtain ⟨s⟩ := parameter hν hρ hρ' m n
  obtain ⟨C,hC⟩ := exists_ratio hν hn' (s.k+2) (3*s.coefficient)
  refine ⟨2*(4*C)^k,one_le_mul_of_one_le_of_one_le (by norm_num)
    (one_le_pow₀ (by linarith [hC.pos])),?_⟩
  intro Ω _ F μ _ J A w a g h o i hb
  have hh := (s.rates hν hρ g h hm).moments hν hρ' hC (by omega) hn hb hk
  rw [mul_pow] at hh
  exact hh.trans_eq (by ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Relative
end
