module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Mirror

/-! For a site reflection, no bond joins the two open sides. After
fixing the wall spins, both halves have the same Gibbs density. Each
receives half the contribution of the wall bonds. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Mirror

open MeasureTheory StatisticalMechanics.PhaseDiagram
open scoped InnerProductSpace Classical

variable {T : Type} {N : ℕ+} (m : Mirror T)

/-- Both endpoints lie on one closed side, possibly in the wall. -/
def SameHalf (x y : T) : Prop :=
  (m.flip x ∉ m.side ∧ m.flip y ∉ m.side) ∨ (x ∉ m.side ∧ y ∉ m.side)

/-- A reading on the closed positive side may also depend on the wall. -/
def ReadsHalf (A : (T → Spin N) → ℝ) : Prop :=
  ∀ ω ξ, (∀ x, m.flip x ∉ m.side → ω x = ξ x) → A ω = A ξ

/-- The full energy is the mean of the two doubled half energies. -/
def Splits (H : (T → Spin N) → ℝ) : Prop :=
  ∀ σ η ζ, 2 * H (m.stitch σ η ζ) =
    H (m.stitch σ η η) + H (m.stitch σ ζ ζ)

theorem splits_of_bonds {E : Type} [Fintype E] (u v : E → T)
    (h : ∀ e, m.SameHalf (u e) (v e)) (B : E → Spin N → Spin N → ℝ)
    {H : (T → Spin N) → ℝ} (hB : ∀ ω, H ω = ∑ e, B e (ω (u e)) (ω (v e)))
    (hs : ∀ ω, H (ω ∘ m.flip) = H ω) : m.Splits H := by
  intro σ η ζ
  have he := hs (m.stitch σ η ζ)
  rw [m.stitch_flip] at he
  rw [two_mul, show H (m.stitch σ η ζ) + H (m.stitch σ η ζ) =
      H (m.stitch σ η ζ) + H (m.stitch σ ζ η) from congrArg (_ + ·) he.symm]
  simp only [hB, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro e _
  rcases h e with ⟨hu,hv⟩ | ⟨hu,hv⟩
  · rw [m.stitch_left σ η ζ η hu, m.stitch_left σ η ζ η hv,
      m.stitch_left σ ζ η ζ hu, m.stitch_left σ ζ η ζ hv]
  · rw [m.stitch_right σ η ζ ζ hu, m.stitch_right σ η ζ ζ hv,
      m.stitch_right σ ζ η η hu, m.stitch_right σ ζ η η hv, add_comm]

def halfReading (β : ℝ) (H A : (T → Spin N) → ℝ) (σ : T → Spin N)
    (η : ↥m.side → Spin N) : ℝ :=
  A (m.stitch σ η η) * Real.exp (β * H (m.stitch σ η η) / 2)

theorem factor (β : ℝ) {H A B : (T → Spin N) → ℝ}
    (h : m.Splits H) (ha : m.ReadsHalf A) (hb : m.ReadsHalf B)
    (σ : T → Spin N) (η ζ : ↥m.side → Spin N) :
    A (m.stitch σ η ζ ∘ m.flip) * B (m.stitch σ η ζ) *
      Real.exp (β * H (m.stitch σ η ζ)) =
        m.halfReading β H B σ η * m.halfReading β H A σ ζ := by
  have hw : β * H (m.stitch σ η ζ) =
      β * H (m.stitch σ η η) / 2 + β * H (m.stitch σ ζ ζ) / 2 := by
    linear_combination β / 2 * h σ η ζ
  rw [m.stitch_flip, ha _ _ (fun _ hx => m.stitch_left σ ζ η ζ hx),
    hb _ _ (fun _ hx => m.stitch_left σ η ζ η hx), hw, Real.exp_add]
  unfold halfReading
  ring

/-- Conditional on the fixed spins, the two open halves integrate independently
with identical unnormalized weights. -/
theorem integral_factor [Fintype T] (β : ℝ) {H A B : (T → Spin N) → ℝ}
    (h : m.Splits H) (ha : m.ReadsHalf A) (hb : m.ReadsHalf B) (σ : T → Spin N) :
    (∫ ζ, ∫ η, A (m.stitch σ η ζ ∘ m.flip) * B (m.stitch σ η ζ) *
      Real.exp (β * H (m.stitch σ η ζ)) ∂spinProduct N ↥m.side ∂spinProduct N ↥m.side) =
    (∫ η, m.halfReading β H B σ η ∂spinProduct N ↥m.side) *
    (∫ ζ, m.halfReading β H A σ ζ ∂spinProduct N ↥m.side) := by
  simp only [m.factor β h ha hb, integral_mul_const, integral_const_mul]

theorem integral_nonneg [Fintype T] (β : ℝ) {H A : (T → Spin N) → ℝ}
    (h : m.Splits H) (hc : Continuous H) (ha : m.ReadsHalf A) (hA : Continuous A) :
    0 ≤ ∫ ω, A (ω ∘ m.flip) * A ω * Real.exp (β * H ω) ∂spinProduct N T := by
  have hr : Continuous fun ω : T → Spin N => ω ∘ m.flip :=
    continuous_pi fun x => continuous_apply (m.flip x)
  apply m.integral_nonneg_of_square
    (((hA.comp hr).mul hA).mul (continuous_const.mul hc).rexp)
  intro σ
  exact ⟨m.halfReading β H A σ, m.factor β h ha ha σ⟩

section Torus

variable [AddCommGroup T] [Fintype T] (p : Site →+ T)

theorem splits_torusEnergy (h : ∀ x i, m.SameHalf x (x + p (Pi.single i 1)))
    (hs : ∀ ω : PeriodicConfig N T, torusEnergy p (ω ∘ m.flip) = torusEnergy p ω) :
    m.Splits (torusEnergy (N := N) p) := by
  apply m.splits_of_bonds (fun e : T × Fin 3 => e.1)
    (fun e => e.1 + p (Pi.single e.2 1)) (fun e => h e.1 e.2)
    (fun _ x y => ⟪x.val,y.val⟫_ℝ) _ hs
  intro ω
  rw [Fintype.sum_prod_type]
  rfl

theorem integral_torusLaw_nonneg (β : ℝ)
    (h : m.Splits (torusEnergy (N := N) p)) {A : PeriodicConfig N T → ℝ}
    (ha : m.ReadsHalf A) (hA : Continuous A) :
    0 ≤ ∫ ω, A (ω ∘ m.flip) * A ω ∂(torusLaw N β p).toMeasure := by
  rw [integral_torusLaw]
  exact div_nonneg (m.integral_nonneg β h (continuous_torusEnergy N p) ha hA)
    (torusPartition_pos N β p).le

end Torus
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Mirror
end
