module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Smoothing.Mirror.Cluster.Key
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Smoothing.Mirror.Cluster.Hide
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Smoothing.Mirror.Pin.Color

/-! # The active record of a local even observable -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Smoothing.Mirror.Cluster

open NonGaussian Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Gap.Arm
open StatisticalMechanics StatisticalMechanics.PhaseDiagram MeasureTheory
open LayerBridge.Twist (graphWeight)
open WallGate
open Classical

variable {A U B Ω : Finset Site} {ω : BondState A} {i : Fin 2} {x y : Site}

variable (o : ↥Ω) {F G : (↥Ω → Circle) → ℝ}

theorem inner_nonneg (ω : BondState A) (a : ↥Ω → Circle) : 0 ≤ inner o ω a :=
  mul_nonneg (kernel_nonneg ω (Uncolored.spin Ω a)) (Real.exp_pos _).le

theorem continuous_inner (ω : BondState A) : Continuous (inner o ω) :=
  (continuous_sample (continuous_kernel ω)).mul (LayerBridge.Twist.continuous_graphWeight _ _ _)

theorem continuous_rotate (U : Finset Site) (ω : BondState A) (u v : ↥Ω → Bool) :
    Continuous (fun a => rotate o U ω a u v) :=
  Pin.continuous_angle _ _ _ _

theorem continuous_read (U B : Finset Site) (ω : BondState A) (hF : Continuous F)
    (u v : ↥Ω → Bool) : Continuous (fun a => read o U B ω F a u v) :=
  (continuous_finsetSum _ fun _ _ => continuous_finsetSum _ fun _ _ =>
    hF.comp (continuous_rotate o U ω _ _)).div_const _

theorem read_one (U B : Finset Site) (ω : BondState A) (a : ↥Ω → Circle)
    (u v : ↥Ω → Bool) : read o U B ω (fun _ => 1) a u v = 1 :=
  hide_one _ _ _ _

theorem rotate_reads (U S : Finset Site) (ω : BondState A)
    (hf : ∀ z w : ↥Ω → Circle, (∀ i ∈ region Ω S, z i = w i) → F z = F w)
    (a : ↥Ω → Circle) :
    Pattern.Reads (labels o U ω 0 S) (labels o U ω 1 S)
      (fun u v => F (rotate o U ω a u v)) := by
  intro u v u' v' hu hv
  refine hf _ _ fun i hi => ?_
  rw [rotate,rotate,Pin.angle,Pin.angle,Uncolored.orient,Uncolored.orient,
    hu _ (Finset.mem_image.mpr ⟨i,hi,rfl⟩),hv _ (Finset.mem_image.mpr ⟨i,hi,rfl⟩)]

theorem reads (ha : A ⊆ Ω) (hu : U ⊆ A) (hb : B ⊆ A) (ω : BondState A)
    (hf : ∀ z w : ↥Ω → Circle, (∀ i ∈ region Ω U, z i = w i) → F z = F w) (a : ↥Ω → Circle) :
    Pattern.Reads (key Ω U B ω 0) (key Ω U B ω 1) (read o U B ω F a) := by
  rw [← intersection o ha hu hb ω 0,← intersection o ha hu hb ω 1]
  exact hide_reads (rotate_reads o U U ω hf a) _ _

theorem symmetric (U B : Finset Site) (ω : BondState A)
    (hf : ∀ z, F (-z) = F z) (a : ↥Ω → Circle) :
    Pattern.Symmetric (read o U B ω F a) := by
  refine hide_symmetric ?_ _ _
  intro u v
  simp only [rotate,Pin.angle_neg,hf]

theorem sum_read {ι : Type} [Fintype ι] (U B : Finset Site) (ω : BondState A)
    (H : ι → (↥Ω → Circle) → ℝ) {C : ℝ} (hh : ∀ z, ∑ i, |H i z| ≤ C)
    (a : ↥Ω → Circle) (u v : ↥Ω → Bool) :
    (∑ i, |read o U B ω (H i) a u v|) ≤ C :=
  sum_hide _ _ (fun i s t => H i (rotate o U ω a s t)) (fun _ _ => hh _) u v

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Smoothing.Mirror.Cluster
end
