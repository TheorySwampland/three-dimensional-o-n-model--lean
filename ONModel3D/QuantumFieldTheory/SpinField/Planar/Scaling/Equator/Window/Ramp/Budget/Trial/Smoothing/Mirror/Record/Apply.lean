module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Smoothing.Mirror.Record.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Smoothing.Mirror.Cluster

/-! A record acts linearly on a function of the wall spins. This
finite sign sum commutes with integration over the opposite end. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Smoothing.Mirror.Record

open MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram LayerBridge.Twist
open Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Gap.Arm
open NonGaussian (betaChi)
open WallGate

variable {Ω : Finset Site}
variable {o : ↥Ω} {s t : Side} {F G : Angles Ω → ℝ}

/-- Apply the table readout to the part of the integrand that still
depends on wall spins. -/
def applyTable (o : ↥Ω) (s : Side) (F : Angles Ω → ℝ) (ω : BondState s.area)
    (a : Angles Ω) (H : Angles Ω → ℝ) :=
  ∑ u, ∑ v, reading o s F ω a u v * H (Cluster.rotate o s.window ω a u v)

variable (ω : BondState s.area)

theorem applyTable_continuous (o : ↥Ω) (hF : Continuous F) (hG : Continuous G) :
    Continuous fun a => applyTable o s F ω a G :=
  continuous_finsetSum _ fun u _ => continuous_finsetSum _ fun v _ =>
    (Cluster.continuous_read o _ _ ω hF u v).mul
      (hG.comp (Cluster.continuous_rotate o s.window ω u v))

theorem applyTable_mul (o : ↥Ω) (F : Angles Ω → ℝ) (a : Angles Ω) (c : ℝ)
    (G : Angles Ω → ℝ) :
    c * applyTable o s F ω a G = applyTable o s F ω a (fun z => c * G z) := by
  simp only [applyTable, Finset.mul_sum, mul_left_comm c]

theorem applyTable_integral (o : ↥Ω) (F : Angles Ω → ℝ) (a : Angles Ω)
    {H : Angles Ω → Angles Ω → ℝ} (hH : ∀ z, Continuous (H z)) :
    (∫ b, applyTable o s F ω a (fun z => H z b) ∂XY.product ↥Ω) =
      applyTable o s F ω a (fun z => ∫ b, H z b ∂XY.product ↥Ω) := by
  have hi (u v) : Integrable (fun b => reading o s F ω a u v *
      H (Cluster.rotate o s.window ω a u v) b) (XY.product ↥Ω) :=
    (continuous_const.mul (hH _)).integrable_of_hasCompactSupport (.of_compactSpace _)
  unfold applyTable
  rw [integral_finsetSum _ fun u _ => integrable_finsetSum _ fun v _ => hi u v]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [integral_finsetSum _ fun v _ => hi u v]
  exact Finset.sum_congr rfl fun _ _ => integral_const_mul _ _

theorem remove_table (hs : Ready o s) (hF : Continuous F) (hf : Reads s F)
    (hG : Continuous G)
    (hg : ∀ z w, (∀ i ∈ region Ω s.wall, z i = w i) → G z = G w) :
    (∫ a, Cluster.inner o ω a * applyTable o s F ω a G ∂XY.product ↥Ω) =
      copies Ω * ∫ a, Cluster.inner o ω a * (F a * G a) ∂XY.product ↥Ω :=
  Cluster.integral o hs.inside hs.window hs.wall ω hF hG hf hg

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Smoothing.Mirror.Record
end
