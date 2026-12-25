module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Heat
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Table.Partition.Posterior

/-! One column of tables with a reading of the configuration, positive/single.md (5), and its first
order, the covariance with the reading. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Walk

open Finset MeasureTheory Report Table.Partition

variable {Ω V : Type} [MeasurableSpace Ω] {μ : Measure Ω} {K : ℕ} (T : Walk μ K)

/-- The mean of a table with a reading `F`. -/
def single (Q : V → Ω → ℝ) (F : Ω → ℝ) (k : ℕ) (ξ : Record K) (a : Entry V) : ℝ :=
  T.mean k ξ fun ω => F ω * T.reading Q k ξ a ω

/-- The noise coefficient of a column, in units of the centered report. -/
def glow (Q : V → Ω → ℝ) (F : Ω → ℝ) (k : Fin K) (ξ : Record K) (a : Entry V) : ℝ :=
  noiseTerm (fun B => #B ≤ 3) (T.drift k ξ)
    (moments (T.mean k.val ξ) (fun _ => 1) fun i => Q (a.2 i))
    (moments (T.mean k.val ξ) (T.signal k ξ) fun i => Q (a.2 i))
    (moments (T.mean k.val ξ) F fun i => Q (a.2 i))
    (moments (T.mean k.val ξ) (fun ω => T.signal k ξ ω * F ω) fun i => Q (a.2 i)) univ /
      (1 - T.drift k ξ ^ 2)

/-- The rest of the step of a column, the drift. -/
def trail (Q : V → Ω → ℝ) (F : Ω → ℝ) (ε : ℝ) (k : Fin K) (ξ : Record K) (a : Entry V) : ℝ :=
  T.single Q F (k.val+1) ξ a - T.single Q F k.val ξ a - ε * T.glow Q F k ξ a

theorem single_step (Q : V → Ω → ℝ) (F : Ω → ℝ) (ε : ℝ) (k : Fin K) (ξ : Record K) (a : Entry V) :
    T.single Q F (k.val+1) ξ a - T.single Q F k.val ξ a =
      ε * T.glow Q F k ξ a + T.trail Q F ε k ξ a := by
  rw [trail]
  ring

theorem known_single (Q : V → Ω → ℝ) (F : Ω → ℝ) (k : ℕ) : Known k (T.single Q F k) := fun ξ ξ' h => by
  funext a
  simp only [single,reading,T.known_mean k h]

theorem known_glow (Q : V → Ω → ℝ) (F : Ω → ℝ) (k : Fin K) : Known k.val (T.glow Q F k) := fun ξ ξ' h => by
  have h₁ : T.signal k ξ = T.signal k ξ' := funext fun ω => T.signal_known k ω ξ ξ' h
  funext a
  simp only [glow,drift,T.known_mean k.val h,h₁]

omit [MeasurableSpace Ω] in
/-- A single slot is centered by the correction. -/
theorem third_slot {E : (Ω → ℝ) → ℝ} (h : E (fun _ => 1) = 1) (Q : V → Ω → ℝ) (x : V) (ω : Ω) :
    Tensor.third E Q (fun _ : Fin 1 => x) ω = Q x ω - E (Q x) := by
  have h₁ : (univ : Finset (Finset (Fin 1))) = {∅,{0}} := by decide
  have h₂ (κ : Series (Fin 1) ℝ) : Tensor.removal κ {0} = -κ {0} := by
    have h₃ := expo_insert (a := (0 : Fin 1)) (B := ∅) (-κ : Series (Fin 1) ℝ) (notMem_empty 0)
    rw [Series.mul_empty,expo_empty,mul_one,Series.slot_apply _ (notMem_empty 0),insert_empty_eq] at h₃
    exact h₃
  have h₃ (κ : Series (Fin 1) ℝ) : Tensor.removal κ ∅ = 1 := expo_empty (-κ : Series (Fin 1) ℝ)
  rw [Tensor.third,Tensor.corrected,h₁,sum_pair (by decide)]
  have h₄ : (∅ : Finset (Fin 1))ᶜ = {0} := by decide
  have h₅ : ({0} : Finset (Fin 1))ᶜ = ∅ := by decide
  let κ₀ : Finset (Fin 1) → ℝ := fun B => if #B ≤ 3 then Tensor.cumulant E (fun _ => Q x) B else 0
  have h₆ : Tensor.removal κ₀ {0} = -κ₀ {0} := h₂ κ₀
  have h₇ : Tensor.removal κ₀ ∅ = 1 := h₃ κ₀
  have h₈ : κ₀ {0} = E (Q x) := by
    simp only [κ₀,card_singleton]
    rw [ite_eq_left (by norm_num),cumulant_single h]
  rw [h₄,h₅,prod_empty,prod_singleton]
  change 1 * Tensor.removal κ₀ {0} + Q x ω * Tensor.removal κ₀ ∅ = _
  rw [h₆,h₇,h₈]
  ring

/-- The first order of a column is the covariance with the reading. -/
theorem single_one {Q : V → Ω → ℝ} (hQ : ∀ a, Tame μ (Q a)) {F : Ω → ℝ} (hF : Tame μ F) (k : ℕ)
    (ξ : Record K) (x : V) : T.single Q F k ξ ⟨1,fun _ => x⟩ =
      T.mean k ξ (fun ω => F ω * Q x ω) - T.mean k ξ F * T.mean k ξ (Q x) := by
  by_cases h : T.mass k ξ = 0
  · simp [single,mean,h]
  · have h₁ : T.mean k ξ (fun _ => 1) = 1 := by
      rw [mean]
      simp only [mul_one]
      exact div_self h
    have h₂ : (fun ω => F ω * T.reading Q k ξ ⟨1,fun _ => x⟩ ω) =
        fun ω => F ω * Q x ω - T.mean k ξ (Q x) * F ω := funext fun ω => by
      rw [reading,third_slot h₁]
      ring
    rw [single,h₂,mean]
    have h₃ : (fun ω => T.density k ξ ω * (F ω * Q x ω - T.mean k ξ (Q x) * F ω)) =
        fun ω => T.density k ξ ω * (F ω * Q x ω) - T.mean k ξ (Q x) * (T.density k ξ ω * F ω) :=
      funext fun ω => by ring
    rw [h₃,integral_sub ((hF.mul (hQ x)).integrable (T.density_integrable k ξ))
      ((hF.integrable (T.density_integrable k ξ)).const_mul _),integral_const_mul,sub_div]
    simp only [mean]
    ring

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Walk
end
