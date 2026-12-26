module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Four.Credit

/-! A linear moment estimate for the sum of the stopped maximum and square function. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Four

open MeasureTheory Finset Ladder Endpoint
open Walk (Entry)
open Ladder.Insert (Scale)
open Report (Record Known)
open Joint (Mark)
open Joint.Control (sheet width width_pos)
open scoped Classical

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {K J m R : ℕ}
  {T : Walk μ K} {S : Low.Stop T} {s w p δ b u : ℝ}
  {Λ : Scale ↥(slab s w R)} {B : One.Column S ↥(slab s w R)} {ξ : Record K}

variable {A C D c z x ρ : ℝ} {ℓ : ℕ} {ι : Type} [Fintype ι] {P : One.Panel B.site m J Λ ι}

theorem power_sum {a b r : ℝ} (hp : 1 ≤ p) (hC : 0 < C) (hr : 0 ≤ r)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a^p + b^p ≤ C * (r^p + 3*r^p)) :
    a+b ≤ 2*(4*C+1)*r := by
  have h₁ : a^p + b^p ≤ ((4*C+1)*r)^p := by
    rw [Real.mul_rpow (by positivity) hr]
    have h₂ : 4*C ≤ (4*C+1)^p := (le_add_of_nonneg_right zero_le_one).trans
      (Real.self_le_rpow_of_one_le (by linarith) hp)
    refine h.trans (le_trans ?_ (mul_le_mul_of_nonneg_right h₂ (by positivity)))
    exact le_of_eq (by ring)
  have h₂ : a ≤ (4*C+1)*r := (Real.rpow_le_rpow_iff ha (by positivity) (zero_lt_one.trans_le hp)).mp
    ((le_add_of_nonneg_right (Real.rpow_nonneg hb _)).trans h₁)
  have h₃ : b ≤ (4*C+1)*r := (Real.rpow_le_rpow_iff hb (by positivity) (zero_lt_one.trans_le hp)).mp
    ((le_add_of_nonneg_left (Real.rpow_nonneg ha _)).trans h₁)
  linarith

/-- The constants are fixed prior to the slab, observation scale and number of reports. -/
structure Moment (p ε D : ℝ) : Prop where
  positive : 0 < ε
  constant : 0 < D
  pay : ∀ {Ω V ι : Type} [MeasurableSpace Ω] {μ : Measure Ω} {J K m : ℕ}
      {T : Walk μ K} {S : Low.Stop T} [Fintype V] [DecidableEq V] [Fintype ι]
      {Λ : Scale V} {τ : ℝ} {B : One.Column S V} {P : One.Panel B.site m J Λ ι}
      {I : Option (Set V)} {a : Record K → ℝ}, B.Meter P I τ (fun ξ => 10 * a ξ) →
      One.Column.strength Λ.v τ ≤ ε →
      let c := One.weight B.site m J Λ I
      let t := S.chance.tree
      ∀ {r : ℝ}, 0 ≤ r → (∀ ξ, ‖B.path c 0 ξ‖ ≤ r) → t.moment p a ≤ r →
        t.moment p (fun ξ => B.peak c ξ + B.pulse c ξ) ≤ D*r

theorem moment (hp : 2 ≤ p) : ∃ ε D, Moment p ε D := by
  obtain ⟨ε,hε,C,hC,h⟩ := One.Column.moment hp
  refine ⟨ε,20*(4*C+1),hε,by positivity,?_⟩
  intro Ω V ι _ μ J K m T S _ _ _ Λ τ B P I a hB hτ c t r hr hstart ha
  have hp' : 0 < p := by linarith
  have h₁ : t.moment p (fun ξ => ‖B.path c 0 ξ‖) ≤ 10*r :=
    (t.moment_le_of_le hp' (fun ξ => by
      rw [abs_of_nonneg (norm_nonneg _)]; exact hstart ξ) hr).trans (by linarith)
  have h₂ : t.moment p (fun ξ => 10*a ξ) ≤ 10*r := by
    rw [t.moment_smul hp',abs_of_pos (by norm_num : (0:ℝ) < 10)]
    exact mul_le_mul_of_nonneg_left ha (by norm_num)
  have h₃ := (h hB hτ).trans (mul_le_mul_of_nonneg_left
    (add_le_add (Real.rpow_le_rpow (t.moment_nonneg _ _) h₁ hp'.le)
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (t.moment_nonneg _ _) h₂ hp'.le)
        (by norm_num : (0:ℝ) ≤ 3))) hC.le)
  exact (t.moment_add_le (by linarith : 1 ≤ p) _ _).trans
    ((power_sum (by linarith) hC (by positivity) (t.moment_nonneg _ _) (t.moment_nonneg _ _) h₃).trans_eq
      (by ring))

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Four
end
