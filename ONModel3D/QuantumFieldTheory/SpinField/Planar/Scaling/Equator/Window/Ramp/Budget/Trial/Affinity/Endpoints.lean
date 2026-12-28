module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Affinity.Comparison

/-! # A pair of prescribed end regions with no direct edge between them -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Affinity

open MeasureTheory Critical.AxialComparison Stress.Fixed.Gap.Arm.Uncolored
open ConstructiveQFT.Model.Ising3D.ScalingLimit.FiniteSpin
open scoped unitInterval

variable {V E : Type} [DecidableEq V]

variable {S T : Finset V} {x y : E → V} {J : E → ℝ} {a b c d : V → ℝ}

def Separate (S T : Finset V) (x y : E → V) (J : E → ℝ) : Prop :=
  ∀ e, J e ≠ 0 → (x e ∉ S ∧ y e ∉ S) ∨ (x e ∉ T ∧ y e ∉ T)

def coupling (S T : Finset V) (x y : E → V) (J : E → ℝ) (a b : V → ℝ) :=
  edges (S ∪ T) x y J (fix S a b)

theorem coupling_positive (hJ : 0 ≤ J) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Ferromagnetic (coupling S T x y J a b) :=
  edges_ferromagnetic _ _ _ hJ fun i => ite_nonneg (ha i) (hb i)

theorem factor_le (h : ∀ i, |a i| ≤ b i) (e : E) :
    |factor S x y a e| ≤ factor S x y b e := by
  have hc (i) : |coeff S a i| ≤ coeff S b i := by
    by_cases hi : i ∈ S
    · simpa only [coeff,ite_eq_left hi] using h i
    simp [coeff,hi]
  rw [factor,abs_mul]
  exact mul_le_mul (hc _) (hc _) (abs_nonneg _) ((abs_nonneg _).trans (hc _))

theorem edge_dom (hJ : 0 ≤ J) (hab : ∀ i, |a i| ≤ b i) :
    Dominated (edges S x y J b) (edges S x y J a) := by
  refine ⟨continuous_edges _ _ _ _ _,?_,?_⟩
  · intro u e
    cases e with
    | inr _ => exact (abs_zero (α := ℝ)).le
    | inl e =>
      have hp := bondStrength_nonneg x y hJ (cap S u) e
      simp only [edges,Sum.elim_inl,abs_mul,abs_of_nonneg hp]
      exact mul_le_mul_of_nonneg_left (factor_le hab _) hp
  intro u v h e
  cases e with
  | inr _ => simp [edges]
  | inl e =>
    have hp := sub_nonneg.mpr (monotone_bondStrength x y hJ (cap_mono S h) e)
    simp only [edges,Sum.elim_inl,← sub_mul,abs_mul,abs_of_nonneg hp]
    exact mul_le_mul_of_nonneg_left (factor_le hab _) hp

theorem coupling_dom (hJ : 0 ≤ J) (ha : ∀ i, |a i| ≤ c i) (hb : ∀ i, |b i| ≤ d i) :
    Dominated (coupling S T x y J c d) (coupling S T x y J a b) := by
  refine edge_dom hJ fun i => ?_
  by_cases hi : i ∈ S
  · simpa only [fix,ite_eq_left hi] using ha i
  simpa only [fix,ite_eq_right hi] using hb i

theorem coupling_incr (hJ : 0 ≤ J) (ha : 0 ≤ a) (hb : 0 ≤ b) (hac : a ≤ c) (hbd : b ≤ d) :
    Increased (coupling S T x y J a b) (coupling S T x y J c d) := by
  have h : Dominated (coupling S T x y J c d) (coupling S T x y J a b) :=
    coupling_dom hJ (fun i => (abs_of_nonneg (ha i)).trans_le (hac i))
      (fun i => (abs_of_nonneg (hb i)).trans_le (hbd i))
  exact ⟨continuous_edges _ _ _ _ _,fun u e => (le_abs_self _).trans (h.absv u e),
    fun u v huv e => (le_abs_self _).trans (h.diff u v huv e)⟩

theorem Separate.branch (h : Separate S T x y J) (u : V → I) (e : E ⊕ V) :
    (∀ a b c, coupling S T x y J a c u e = coupling S T x y J b c u e) ∨
    (∀ a b c, coupling S T x y J a b u e = coupling S T x y J a c u e) := by
  cases e with
  | inr _ => exact .inl (fun _ _ _ => rfl)
  | inl e =>
    by_cases he : J e = 0
    · exact .inl (fun _ _ _ => by simp [coupling,edges,bondStrength,he])
    rcases h e he with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
    · exact .inl (fun _ _ _ => by simp [coupling,edges,factor,coeff,fix,h₁,h₂])
    right
    intro a b c
    by_cases hx : x e ∈ S <;> by_cases hy : y e ∈ S <;>
      simp [coupling,edges,factor,coeff,fix,h₁,h₂,hx,hy]

theorem Separate.combine (h : Separate S T x y J) (a b c d : V → ℝ) :
    coupling S T x y J a d + coupling S T x y J c b - coupling S T x y J c d =
      coupling S T x y J a b := by
  funext u e
  simp only [Pi.add_apply,Pi.sub_apply]
  rcases h.branch u e with hb | hb
  · rw [hb a c d,hb a c b,add_sub_cancel_left]
  rw [hb c b d,hb a b d,add_sub_cancel_right]

theorem Separate.single (h : Separate S T x y J) (u : V → I) (e : E ⊕ V) :
    coupling S T x y J a d u e = coupling S T x y J c d u e ∨
    coupling S T x y J c b u e = coupling S T x y J c d u e :=
  (h.branch u e).imp (fun hb => hb a c d) (fun hb => hb c b d)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Affinity
end
