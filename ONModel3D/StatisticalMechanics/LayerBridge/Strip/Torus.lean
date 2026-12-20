module

public import ONModel3D.StatisticalMechanics.LayerBridge.Strip.Induced
public import ONModel3D.StatisticalMechanics.LayerBridge.Twist.Test
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Charge.PhasePair

/-! At fixed transverse projections the remaining phases follow a circle
model on the torus, os/vector/bridge.md, lines 50–61. The conditional
average uses the full continuous spin reconstruction, even at zero radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Strip

open MeasureTheory PhaseDiagram
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical

variable {N : ℕ+} {i j : Fin N} {T : Type}

def project (i j : Fin N) (σ : T → Spin N) : T → Charge.Disc i j :=
  fun x => Charge.spinProj i j (σ x)

theorem continuous_project (i j : Fin N) : Continuous (project (T := T) i j) :=
  continuous_pi fun x => (Charge.continuous_spinProj i j).comp (continuous_apply x)

theorem project_joined (hij : i ≠ j) (U : T → Charge.Disc i j) (z : T → Circle) :
    project i j (Charge.joined T hij (U,z)) = U :=
  funext fun x => Charge.spinProj_joinSpin hij (U x) (z x)

variable [AddCommGroup T] [Fintype T]

def angles (hij : i ≠ j) (β : ℝ) (p : Site →+ T) (F : C(T → Spin N,ℝ))
    (U : T → Charge.Disc i j) : ℝ :=
  Twist.average (Twist.graphWeight Prod.fst (torusTarget p)
    (coupling β p (fun x => Charge.discRadius (U x)))) (fun z => F (Charge.joined T hij (U,z)))

theorem angles_eq_torus (hij : i ≠ j) (β : ℝ) (p : Site →+ T) (F : C(T → Spin N,ℝ))
    (U : T → Charge.Disc i j) :
    angles hij β p F U =
      (∫ z, F (Charge.joined T hij (U,z)) * torusWeight β p (Charge.joined T hij (U,z))
        ∂XY.product T) / (∫ z, torusWeight β p (Charge.joined T hij (U,z)) ∂XY.product T) := by
  have he : coupling β p (fun x => Charge.discRadius (U x)) = Charge.Needle.phaseCoupling β p U := by
    funext e
    exact mul_assoc _ _ _
  rw [angles, Twist.average, Twist.graphWeight_eq, he]
  simp only [Charge.Needle.weight_joined, mul_left_comm _ (Real.exp _), integral_const_mul,
    mul_div_mul_left _ _ (Real.exp_pos _).ne']
  rfl

private theorem integral_weight_pos (hij : i ≠ j) (β : ℝ) (p : Site →+ T)
    (U : T → Charge.Disc i j) :
    0 < ∫ z, torusWeight β p (Charge.joined T hij (U,z)) ∂XY.product T :=
  Twist.total_pos (continuous_curry U
    ((continuous_torusWeight N β p).comp (Charge.continuous_joined T hij))) (fun _ => Real.exp_pos _)

theorem continuous_angles (hij : i ≠ j) (β : ℝ) (p : Site →+ T) (F : C(T → Spin N,ℝ)) :
    Continuous (angles hij β p F) := by
  have hc (f : (T → Charge.Disc i j) → (T → Circle) → ℝ) (hf : Continuous f.uncurry) :
      Continuous (fun U => ∫ z, f U z ∂XY.product T) :=
    continuousOn_univ.mp (continuousOn_integral_of_compact_support (f := f)
      isCompact_univ hf.continuousOn (fun _ z _ hz => (hz (Set.mem_univ z)).elim))
  have hw := (continuous_torusWeight N β p).comp (Charge.continuous_joined T hij)
  have hf := F.continuous.comp (Charge.continuous_joined T hij)
  rw [show angles hij β p F = _ from funext (angles_eq_torus hij β p F)]
  exact (hc (fun U z => F (Charge.joined T hij (U,z)) *
    torusWeight β p (Charge.joined T hij (U,z))) (hf.mul hw)).div
      (hc (fun U z => torusWeight β p (Charge.joined T hij (U,z))) hw)
      fun U => (integral_weight_pos hij β p U).ne'

theorem integral_angles (hij : i ≠ j) (β : ℝ) (p : Site →+ T) (F : C(T → Spin N,ℝ)) :
    (∫ σ, F σ ∂(torusLaw N β p).toMeasure) =
      ∫ σ, angles hij β p F (project i j σ) ∂(torusLaw N β p).toMeasure := by
  have hc : Continuous (fun σ => angles hij β p F (project i j σ)) :=
    (continuous_angles hij β p F).comp (continuous_project i j)
  have hw := continuous_torusWeight N β p
  rw [integral_torusLaw, integral_torusLaw,
    Charge.integral_joined T hij (F.continuous.fun_mul hw),
    Charge.integral_joined T hij (hc.fun_mul hw)]
  apply congrArg (fun r => r / torusPartition N β p)
  apply integral_congr_ae
  filter_upwards with U
  simp only [project_joined, integral_const_mul, angles_eq_torus,
    div_mul_cancel₀ _ (integral_weight_pos hij β p U).ne']

end QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Strip
end
end
