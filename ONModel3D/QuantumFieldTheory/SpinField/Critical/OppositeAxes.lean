module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.PlanarComparison
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Periodic

/-! The orthogonal component comparison for periodic laws. All sites
are sent through the same quotient, without requiring their images to
be distinct. The unnormalized comparison cancels the common partition. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical

open MeasureTheory Filter StatisticalMechanics.PhaseDiagram
open scoped Topology InnerProductSpace

variable {N : ℕ+} {ν : ProbabilityMeasure (SpinConfiguration N)} {i j : Fin N}
  {n m : ℕ}

def OppositeAxes (ν : ProbabilityMeasure (SpinConfiguration N)) (i j : Fin N) : Prop :=
  ∀ (n m : ℕ) (z : Fin n → Site) (w : Fin m → Site),
    spinMoment ν (Fin.append (fun _ : Fin n => i) (fun _ : Fin m => j)) (Fin.append z w) ≤
      spinMoment ν (fun _ => i) z * spinMoment ν (fun _ => j) w

theorem spinMoment_append (ν : ProbabilityMeasure (SpinConfiguration N))
    (l : Fin n → Fin N) (q : Fin m → Fin N) (z : Fin n → Site) (w : Fin m → Site) :
    spinMoment ν (Fin.append l q) (Fin.append z w) =
      ∫ η, (∏ i, (η (z i)).val (l i)) * (∏ j, (η (w j)).val (q j)) ∂ν.toMeasure := by
  simp only [spinMoment,Fin.prod_univ_add,Fin.append_left,Fin.append_right]

theorem oppositeAxes_of_tendsto {ι : Type} {L : Filter ι} [L.NeBot]
    {u : ι → ProbabilityMeasure (SpinConfiguration N)}
    (hu : Tendsto u L (𝓝 ν)) (h : ∀ᶠ k in L, OppositeAxes (u k) i j) :
    OppositeAxes ν i j := by
  intro n m z w
  exact le_of_tendsto_of_tendsto
    (((continuous_spinMoment _ _).tendsto ν).comp hu)
    ((((continuous_spinMoment _ _).tendsto ν).comp hu).mul
      (((continuous_spinMoment _ _).tendsto ν).comp hu)) (h.mono fun _ hk => hk _ _ z w)

theorem planar_torus_opposite {T : Type} [AddCommGroup T] [Fintype T]
    {β : ℝ} (hb : 0 ≤ β) (p : Site →+ T) : OppositeAxes (torusState 2 β p) 0 1 := by
  intro n m z w
  let u (e : T × Fin 3) := e.1
  let v (e : T × Fin 3) := e.1 + p (Pi.single e.2 1)
  have hw (η : PeriodicConfig 2 T) :
      torusWeight β p η = Real.exp (∑ e, β * ⟪(η (u e)).val,(η (v e)).val⟫_ℝ) := by
    simp only [torusWeight,torusEnergy,Fintype.sum_prod_type,Finset.mul_sum,u,v]
  have h := AxialComparison.planar_integral_comparison u v (J := fun _ => β)
    (fun _ => hb) (torusWeight β p) hw (p ∘ z) (p ∘ w)
  have hz := continuous_spinProduct (N := 2) (fun _ => 0) z
  have hw' := continuous_spinProduct (N := 2) (fun _ => 1) w
  rw [spinMoment_append,spinMoment,spinMoment,torusState]
  rw [integral_periodLaw p _ (show Continuous fun η : SpinConfiguration 2 =>
      (∏ i, (η (z i)).val 0) * ∏ j, (η (w j)).val 1 from hz.mul hw'),
    integral_periodLaw p _ hz,integral_periodLaw p _ hw',
    integral_torusLaw,integral_torusLaw,integral_torusLaw,div_mul_div_comm]
  have hpos := torusPartition_pos 2 β p
  rw [div_le_div_iff₀ hpos (mul_pos hpos hpos),← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ hpos.le
  rw [mul_comm _ (torusPartition 2 β p)]
  exact h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical
end
