module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Screen.Period.Compare.Bounded
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Screen.Period.Compare.Cost
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Screen.Period.Compare.Quadratic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Screen.Period.Local.Cut

/-! # Uniform comparison between a chart and the full free state -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Screen.Period.Compare

open Construction Construction.WallGate
open StatisticalMechanics StatisticalMechanics.PhaseDiagram StatisticalMechanics.LayerBridge
open MeasureTheory Filter NonGaussian
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {r s N : ℕ} {C ε : ℝ}
    {X Y F : Observable} {x y : Site}

/-- The test can grow with the radius. Only its second moment under the common
reference measure enters the error. -/
theorem square (hν : IsFreeBoundaryState betaChi ν) (ht : Current.BoundedTwist)
    (hε : 0 < ε) :
    ∃ M : ℕ, 1 ≤ M ∧ ∀ (r s N : ℕ), 1 ≤ r → M*r ≤ s → 4*s ≤ N →
      ∀ {V E : Type} [Fintype V] [Fintype E] {u v : E → V} {φ : Site → V},
      Local.Chart u v φ N → ∀ F : Observable, Continuous F → DependsOn F (box r : Set Site) →
        |Twist.average (Twist.graphWeight u v (fun _ => betaChi)) (Local.read φ F) -
          ∫ σ, F σ ∂ν.toMeasure|^2 ≤ ε^2 * ∫ σ, F σ ^ 2 ∂(freeCube s).toMeasure := by
  obtain ⟨M,C,hM,hC,hh,hcost⟩ := small_cost ht hε
  refine ⟨M,hM,?_⟩
  intro r s N hr hm hs V E _ _ u v φ hc F hf hl
  have hrs := (Nat.le_mul_of_pos_left r hM).trans hm
  have hs₀ : 0 < s := hr.trans hrs
  have hC₀ : 0 < C := by linarith
  have h := hcost r s hr hm
  have hd (t : ℝ) : DependsOn (fun σ => (F σ + t)^2) (box r : Set Site) :=
    fun _ _ he => congrArg (fun a : ℝ => (a+t)^2) (hl he)
  refine (square_bound ν (freeCube s) hC
    (Twist.continuous_graphWeight u v (fun _ => betaChi))
    (Twist.graphWeight_pos _ _ _) (Local.continuous_read φ hf) hf ?_ ?_).trans
    (mul_le_mul_of_nonneg_right hh (integral_nonneg fun _ => sq_nonneg _))
  · exact fun t => hc.upper_of_le (X := fun σ => (F σ + t)^2) hrs hs₀ hs h hC₀
      ((hf.add continuous_const).pow 2) (hd t) (fun _ => sq_nonneg _)
  · exact fun t => full_upper (F := fun σ => (F σ + t)^2) hν hrs hs₀ h hC₀
      ((hf.add continuous_const).pow 2) (hd t) (fun _ => sq_nonneg _)

/-- Uniform comparison for continuous tests on the common lattice patch. -/
theorem uniform (hν : IsFreeBoundaryState betaChi ν) (ht : Current.BoundedTwist)
    (hε : 0 < ε) :
    ∃ K : ℕ, 1 ≤ K ∧ ∀ (r N : ℕ), 1 ≤ r → K*r ≤ N →
      ∀ {V E : Type} [Fintype V] [Fintype E] {u v : E → V} {φ : Site → V},
      Local.Chart u v φ N → ∀ (F : Observable) (B : ℝ), Continuous F →
        DependsOn F (box r : Set Site) → (∀ σ, |F σ| ≤ B) →
        |Twist.average (Twist.graphWeight u v (fun _ => betaChi)) (Local.read φ F) -
          ∫ σ, F σ ∂ν.toMeasure| ≤ ε * B := by
  obtain ⟨M,hM,hs⟩ := square hν ht hε
  refine ⟨4*M,by omega,?_⟩
  intro r N hr hm V E _ _ u v φ hc F B hf hl hb
  rw [mul_assoc] at hm
  have hq := hs r (M*r) N hr le_rfl hm hc F hf hl
  have hp : 0 ≤ B := (abs_nonneg _).trans (hb (exterior 0))
  have hg : (∫ σ, F σ ^ 2 ∂(freeCube (M*r)).toMeasure) ≤ B^2 := by
    have hi : Integrable (fun σ => F σ ^ 2) (freeCube (M*r)).toMeasure :=
      (hf.pow 2).integrable_of_hasCompactSupport (.of_compactSpace _)
    refine (integral_mono hi (integrable_const (B^2)) ?_).trans_eq ?_
    · intro σ
      exact (sq_abs _).symm.le.trans (pow_le_pow_left₀ (abs_nonneg _) (hb σ) 2)
    · rw [integral_const,probReal_univ,one_smul]
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow]
  exact hq.trans (mul_le_mul_of_nonneg_left hg (sq_nonneg _))

/-- Uniform comparison for all bounded Borel tests, including events. -/
theorem bounded (hν : IsFreeBoundaryState betaChi ν) (ht : Current.BoundedTwist)
    (hε : 0 < ε) :
    ∃ K : ℕ, 1 ≤ K ∧ ∀ (r N : ℕ), 1 ≤ r → K*r ≤ N →
      ∀ {V E : Type} [Fintype V] [Fintype E] {u v : E → V} {φ : Site → V},
      Local.Chart u v φ N → ∀ (F : Observable) (B : ℝ), Measurable F →
        DependsOn F (box r : Set Site) → (∀ σ, |F σ| ≤ B) →
        |Twist.average (Twist.graphWeight u v (fun _ => betaChi)) (Local.read φ F) -
          ∫ σ, F σ ∂ν.toMeasure| ≤ ε * B := by
  obtain ⟨K,hK,h⟩ := uniform hν ht hε
  refine ⟨K,hK,?_⟩
  intro r N hr hm V E _ _ u v φ hc F B hf hl hb
  exact bounded_of_continuous (Twist.continuous_graphWeight _ _ _)
    (fun G => h r N hr hm hc G B) hf hl hb

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Screen.Period.Compare
end
