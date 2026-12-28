module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Affinity.Orthogonal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Affinity.Reverse
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Uncolored.Sign

/-!
# Sign partitions at two prescribed ends

An arbitrary first color weakens a positive first-color envelope.
Each added second-color bond is nonnegative. Changing both ends
in this direction gives the lower comparison. Changing the ends
in opposite directions gives the upper comparison.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Affinity

open MeasureTheory Critical.AxialComparison Stress.Fixed.Gap.Arm.Uncolored
open ConstructiveQFT.Model.Ising3D.ScalingLimit.FiniteSpin
open scoped unitInterval

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]

variable {A B X Y U W : Coupling V E}

def response (p q : E → V → ℕ) (A B : Coupling V E) : ℝ :=
  ∫ u, jointWeight p q A B u ∂Measure.pi fun _ => amplitudePrior

theorem parallel (p q : E → V → ℕ)
    (hA : Ferromagnetic A) (hB : Ferromagnetic B)
    (hX : Dominated A X) (hY : Increased B Y)
    (hU : Dominated A U) (hW : Increased B W)
    (hd : ∀ u e, X u e = A u e ∨ U u e = A u e) :
    response p q X Y * response p q U W ≤
      response p q A B * response p q (X + U - A) (Y + W - B) := by
  refine compare_integrals amplitudePrior ((hA.block p).combine (hB.block q))
    (continuous_jointWeight p q hX.continuous hY.continuous)
    (continuous_jointWeight p q hU.continuous hW.continuous)
    (continuous_jointWeight p q ((hX.continuous.add hU.continuous).sub hA.continuous)
      ((hY.continuous.add hW.continuous).sub hB.continuous))
    (relative_jointWeight p q hB.toIncreasing hX hY)
    (relative_jointWeight p q hB.toIncreasing hU hW) ?_
  intro u
  let v := otherBlock u
  have he : partition p X u * partition p U u ≤ partition p A u * partition p (X + U - A) u :=
    Orthogonal.compare p (hX.absv u) (hU.absv u) (hd u)
  have hg : partition q Y v * partition q W v ≤ partition q B v * partition q (Y + W - B) v := by
    refine sign_partition_lattice q (hB.nonneg v) (hY.le v) (hW.le v) ?_
    intro e
    simp only [Pi.sub_apply,Pi.add_apply]
    exact le_of_eq (by ring)
  unfold jointWeight
  rw [mul_mul_mul_comm,mul_mul_mul_comm (partition p A u)]
  exact mul_le_mul he hg (mul_nonneg (partition_positive _ _ _).le (partition_positive _ _ _).le)
    (mul_nonneg (partition_positive _ _ _).le (partition_positive _ _ _).le)

theorem opposed (p q : E → V → ℕ)
    (hA : Ferromagnetic A) (hB : Ferromagnetic B)
    (hX : Dominated A X) (hY : Increased B Y)
    (hU : Increased A U) (hW : Dominated B W) :
    response p q A B * response p q (X + U - A) (Y + W - B) ≤
      response p q U W * response p q X Y := by
  have hP := (hA.block p).combine (hB.block q)
  refine opposite_integrals amplitudePrior hP
    (continuous_jointWeight p q hU.continuous hW.continuous)
    (continuous_jointWeight p q hX.continuous hY.continuous)
    (continuous_jointWeight p q ((hX.continuous.add hU.continuous).sub hA.continuous)
      ((hY.continuous.add hW.continuous).sub hB.continuous)) ?_
    (relative_jointWeight p q hB.toIncreasing hX hY) ?_
  · intro u v e
    have h := relative_jointWeight q p hA.toIncreasing hW hU _ _ (antitone_otherBlock e)
    apply (div_le_div_iff₀ (hP.pos _) (hP.pos _)).mpr
    have hs (u : V → I) : otherBlock (otherBlock u) = u := by funext i; simp [otherBlock]
    simpa only [jointWeight,hs,mul_comm,mul_left_comm,mul_assoc] using h
  intro u
  let v := otherBlock u
  have hx : partition p (X + U - A) u * partition p A u ≤ partition p X u * partition p U u := by
    refine Critical.Amplitude.signed_ratio p (hX.absv u) ?_
    intro e
    simp only [Pi.sub_apply,Pi.add_apply]
    rw [sub_right_comm,add_sub_cancel_left,abs_of_nonneg (sub_nonneg.mpr (hU.le u e))]
  have hy : partition q (Y + W - B) v * partition q B v ≤ partition q W v * partition q Y v := by
    refine Critical.Amplitude.signed_ratio q (hW.absv v) ?_
    intro e
    simp only [Pi.sub_apply,Pi.add_apply]
    rw [add_sub_right_comm,add_sub_cancel_right,abs_of_nonneg (sub_nonneg.mpr (hY.le v e))]
  unfold jointWeight
  rw [mul_mul_mul_comm,mul_mul_mul_comm (partition p U u),mul_comm (partition p U u)]
  exact mul_le_mul hx hy (mul_nonneg (partition_positive _ _ _).le (partition_positive _ _ _).le)
    (mul_nonneg (partition_positive _ _ _).le (partition_positive _ _ _).le)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Affinity
end
