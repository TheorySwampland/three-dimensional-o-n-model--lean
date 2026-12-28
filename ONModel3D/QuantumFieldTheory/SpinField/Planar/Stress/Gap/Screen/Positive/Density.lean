module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Screen.Positive.Action
public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Plane.Opposite
public import ONModel3D.StatisticalMechanics.LeeYang.Comparison
public import ONModel3D.StatisticalMechanics.LeeYang.Pressure

/-! Opposite monotonicity of the coordinate means in two nonnegative fields. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Screen.Positive.Plane

open Construction Construction.WallGate StatisticalMechanics StatisticalMechanics.PhaseDiagram
open StatisticalMechanics.LayerBridge NonGaussian MeasureTheory Filter
open scoped Topology

open StatisticalMechanics.Stiffness
open scoped InnerProductSpace

variable {V E : Type} [Fintype V] [Fintype E]

open OrderedPhase.Radial (Density splitTwo)
open Critical.AxialComparison (radius otherBlock antitone_otherBlock radius_mono radius_nonneg)

variable (x y : E → V) {J : E → ℝ} {a b : V → ℝ}

def radial (hJ : 0 ≤ J) (ha : 0 ≤ a) (hb : 0 ≤ b) : OrderedPhase.Radial.Graph V E where
  x := x
  y := y
  J := J
  K := J
  h := a
  g := b
  hJ := hJ
  hK := hJ
  hh := ha
  hg := hb

theorem density (hJ : 0 ≤ J) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Density splitTwo (radial x y hJ ha hb) (LeeYang.prior V 2)
      (fun η => Real.exp (action x y J a b η)) 1 := by
  refine ⟨one_pos, fun H _ => ?_⟩
  rw [one_mul]
  refine integral_congr_ae (.of_forall fun σ => ?_)
  dsimp only
  rw [mul_comm]
  refine congrArg (_ * ·) ?_
  simp only [OrderedPhase.Radial.Graph.boltzmann, radial, action, Slab.act, Capacity.exchange, LeeYang.projection,
    OrderedPhase.Radial.left, OrderedPhase.Radial.right, OrderedPhase.Radial.spin, Function.comp_apply,
    splitTwo.left, splitTwo.right, splitTwo.fst, splitTwo.snd, ← mul_add,
    OrderedPhase.Radial.proj_add_compl, Finset.sum_add_distrib, add_assoc]

theorem opposite (hJ : 0 ≤ J) (ha : 0 ≤ a) (hb : 0 ≤ b) (i j : V) :
    LeeYang.covariance (action x y J a b) (fun σ => (σ i).val 1) (fun σ => (σ j).val 0) ≤ 0 := by
  have hp := (density x y hJ ha hb).positive_right
    (H := fun z => -(z i).2.1) (r := fun _ => 0)
    (t := fun w => -radius (otherBlock w) i)
    ((continuous_fst.comp (continuous_snd.comp (continuous_apply i))).neg) (.face i)
    (fun _ _ _ => by rw [zero_add, neg_mul]; rfl) (by
      intro w w' hw
      have h := antitone_otherBlock hw
      have hg := splitTwo.Q.good x y hJ hb
      simp only [zero_add, neg_mul, neg_le_neg_iff]
      exact mul_le_mul (radius_mono h i) (hg.mono (.face i) h) (hg.mem (.face i) _).1
        (radius_nonneg _ _)) j
  simp only [Function.comp_apply, splitTwo.snd] at hp
  rw [← neg_nonneg, ← LeeYang.covariance_neg_left]
  exact Slab.covariance_nonneg (continuous_action _ _ _ _ _) hp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Screen.Positive.Plane
end
