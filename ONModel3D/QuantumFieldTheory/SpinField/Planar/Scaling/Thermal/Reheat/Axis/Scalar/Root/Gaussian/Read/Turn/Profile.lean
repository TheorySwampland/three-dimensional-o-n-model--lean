module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Read.Turn.Weight
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Read.Turn.Kernel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Law.Limit.Recording
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Grid.Cube
import Mathlib.Tactic.Ring

/-! The report tests of a turned public frame are the moved tests of the first
frame. Values are transported, and the six velocities transform by the same
matrix as the labels of the coefficients. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Read.Turn

open Critical MeasureTheory Matrix
open QFTInfra.Foundation StatisticalMechanics.PhaseDiagram
open Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Mesh
open Stress.Shear.Net.Law Stress.Shear.Net.Law.Limit

variable {O : Stress.Tensor} {g₀ : SpinGroup 3}

theorem turn_sum {ι : Type*} [Fintype ι] (g : SpinGroup 3) (c : ι → ℝ) (v : ι → Point 2) :
    Grid.turn g (∑ i, c i • v i) = ∑ i, c i • Grid.turn g (v i) := by
  have h := map_sum (AddMonoidHom.mk' (Grid.turn g) (Grid.turn_add g)) (fun i => c i • v i)
    Finset.univ
  exact h.trans (Finset.sum_congr rfl fun i _ => Grid.turn_smul g (c i) (v i))

private theorem row_sum (hO : Oᵀ * O = 1) (i : Fin 3) :
    (Pi.single i 1 : Point 2) = O *ᵥ ∑ j, O i j • (Pi.single j 1 : Point 2) := by
  have h : (∑ j, O i j • (Pi.single j 1 : Point 2)) = Oᵀ *ᵥ Pi.single i 1 :=
    (column_sum Oᵀ i).symm
  rw [h,mulVec_mulVec,mul_eq_one_comm.mp hO,one_mulVec]

theorem velocity_turn (hO : Oᵀ * O = 1) (k : ℝ) (c : Chain.Label) (y : Point 2) :
    Grid.Window.velocity k c (O *ᵥ y) =
      O *ᵥ ∑ b, label O c b • Grid.Window.velocity k b y := by
  obtain ⟨s,i⟩ := c
  rw [Fintype.sum_prod_type,Fin.sum_univ_two]
  fin_cases s
  · have h₁ : ∑ j, label O (0,i) (1,j) • Grid.Window.velocity k (1,j) y = 0 :=
      Finset.sum_eq_zero fun j _ => by simp [label]
    change _ = O *ᵥ (_ + ∑ j, label O (0,i) (1,j) • Grid.Window.velocity k (1,j) y)
    rw [h₁,add_zero]
    have h₂ : ∑ j, label O (0,i) (0,j) • Grid.Window.velocity k (0,j) y =
        -(k • ∑ j, O i j • (Pi.single j 1 : Point 2)) := by
      rw [Finset.smul_sum,← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp [label,Grid.Window.velocity,Chain.probe,smul_comm k]
    refine Eq.trans ?_ (congrArg (O *ᵥ ·) h₂).symm
    dsimp only
    rw [mulVec_neg,mulVec_smul,← row_sum hO]
    simp [Grid.Window.velocity,Chain.probe]
  · have h₀ : ∑ j, label O (1,i) (0,j) • Grid.Window.velocity k (0,j) y = 0 :=
      Finset.sum_eq_zero fun j _ => by simp [label]
    change _ = O *ᵥ (∑ j, label O (1,i) (0,j) • Grid.Window.velocity k (0,j) y + _)
    rw [h₀,zero_add]
    have h₂ : ∑ j, label O (1,i) (1,j) • Grid.Window.velocity k (1,j) y =
        -(O.det • (y ⨯₃ ∑ j, O i j • (Pi.single j 1 : Point 2))) := by
      rw [map_sum,Finset.smul_sum,← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp [label,Grid.Window.velocity,Chain.probe,smul_smul]
    refine Eq.trans ?_ (congrArg (O *ᵥ ·) h₂).symm
    dsimp only
    rw [mulVec_neg,mulVec_smul,← Chain.ortho_cross hO,← row_sum hO]
    simp only [Grid.Window.velocity,Chain.probe,Fin.mk_one,one_ne_zero,↓reduceIte,smul_zero,zero_add]

theorem inverse_turn (g : SpinGroup 3) (y : Point 2) :
    Grid.turn (g₀ * g)⁻¹ (Grid.turn g₀ y) = Grid.turn g⁻¹ y := by
  rw [_root_.mul_inv_rev,Grid.turn_mul,Grid.turn_inv]

theorem profile_value (W : Grid.Window) (k : ℝ) (g : SpinGroup 3) (y : Point 2) :
    W.profile k none (g₀ * g) (Grid.turn g₀ y) = W.profile k none g y := by
  change W.value _ = W.value _
  rw [inverse_turn]

theorem profile_velocity (hO : Oᵀ * O = 1) (h₀ : ∀ x, Grid.turn g₀ x = O *ᵥ x)
    (W : Grid.Window) (k : ℝ) (g : SpinGroup 3) (c : Chain.Label) (y : Point 2) :
    W.profile k (some c) (g₀ * g) (Grid.turn g₀ y) =
      ∑ b, label O c b * W.profile k (some b) g y := by
  change fderiv ℝ W.value (Grid.turn (g₀ * g)⁻¹ (Grid.turn g₀ y))
    (Grid.turn (g₀ * g)⁻¹ (Grid.Window.velocity k c (Grid.turn g₀ y))) = _
  rw [inverse_turn,h₀ y,velocity_turn hO,← h₀,inverse_turn,turn_sum,map_sum]
  exact Finset.sum_congr rfl fun b _ => by rw [map_smul,smul_eq_mul]; rfl

variable (W : Grid.Window) (H : Grid.Marks) (k : ℕ) (hk : 1 ≤ (k:ℝ)) (M Δ : ℝ) (a : Spacing)

/-- The public design with a turned frame. -/
def act (g₀ : SpinGroup 3) (ω : Grid.Net.Public H) : Grid.Net.Public H := (ω.1,g₀ * ω.2.1,ω.2.2)

theorem position_turn (h₀ : ∀ x, Grid.turn g₀ x = O *ᵥ x) (g : SpinGroup 3) (i : Site)
    (y : Point 2) : O *ᵥ y - Sensor.position k a 0 (g₀ * g) i =
      Grid.turn g₀ (y - Sensor.position k a 0 g i) := by
  rw [Sensor.position,Sensor.position,zero_add,zero_add,Grid.turn_mul,Grid.turn_sub,
    Grid.turn_smul,h₀ y]

theorem sample_value (h₀ : ∀ x, Grid.turn g₀ x = O *ᵥ x) (g : SpinGroup 3) (u : ℝ)
    (i : Site) (y : Point 2) :
    Sensor.sample W k hk (g₀ * g) u none Δ a (Sensor.position k a 0 (g₀ * g) i) (O *ᵥ y) =
      Sensor.sample W k hk g u none Δ a (Sensor.position k a 0 g i) y := by
  rw [Sensor.sample_apply,Sensor.sample_apply,Sensor.raw,Sensor.raw,position_turn k a h₀,
    ← Grid.turn_smul,← Grid.turn_smul,profile_value]

theorem sample_velocity (hO : Oᵀ * O = 1) (h₀ : ∀ x, Grid.turn g₀ x = O *ᵥ x)
    (g : SpinGroup 3) (u : ℝ) (c : Chain.Label) (i : Site) (y : Point 2) :
    Sensor.sample W k hk (g₀ * g) u (some c) Δ a (Sensor.position k a 0 (g₀ * g) i) (O *ᵥ y) =
      ∑ b, label O c b *
        Sensor.sample W k hk g u (some b) Δ a (Sensor.position k a 0 g i) y := by
  simp only [Sensor.sample_apply,Sensor.raw]
  rw [position_turn k a h₀,← Grid.turn_smul,← Grid.turn_smul,profile_velocity hO h₀,
    Finset.mul_sum,Finset.mul_sum]
  exact Finset.sum_congr rfl fun b _ => by ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Read.Turn
end
