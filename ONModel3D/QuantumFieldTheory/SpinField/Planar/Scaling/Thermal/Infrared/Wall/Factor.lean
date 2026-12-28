module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Wall.Cut
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Approximation.Double
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Approximation.Double

/-! Temperature change acts by a common positive power on every
unnormalized graph weight. Thus the exact identities for one and two
cuts carry over before any marginal integral is taken. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Wall

open MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram StatisticalMechanics.LayerBridge
open Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Visible
open Stress.Fixed.Construction.Visible.Wall
open LayerBridge.Twist NonGaussian WallGate
open XY.Current (internalBonds mem_internal)

variable {Ω S T : Finset Site} {p r n i : ℕ} {β C : ℝ}

open NonGaussian.Threshold (betaChi_pos)
variable {D E : Finset LatticeBond}

theorem weight (β : ℝ) (o : ↥Ω) (D : Finset LatticeBond) (x : ↥Ω → Circle) :
    Tube.weight β o D x = (Tube.weight betaChi o D x)^(β/betaChi) := by
  rw [Tube.weight,Tube.weight,graphWeight,graphWeight,Real.rpow_def_of_pos (Real.exp_pos _),
    Real.log_exp,Finset.sum_mul]
  refine congrArg Real.exp (Finset.sum_congr rfl fun e _ => ?_)
  simp only [Tube.coupling]
  split
  · have hh := betaChi_pos.ne'
    field_simp
  rw [zero_mul,zero_mul]

theorem induced_power (β : ℝ) (o : ↥Ω) (S : Finset Site) (x : ↥Ω → Circle) :
    induced β o S x = (induced betaChi o S x)^(β/betaChi) := by
  rw [← Tube.weight_internal,← Tube.weight_internal,weight]

theorem good_weight (β : ℝ) (o : ↥Ω) (D : Finset LatticeBond) : Good (Tube.weight β o D) :=
  ⟨continuous_graphWeight _ _ _,graphWeight_pos _ _ _⟩

theorem good_induced (β : ℝ) (o : ↥Ω) (S : Finset Site) : Good (induced β o S) :=
  ⟨continuous_graphWeight _ _ _,graphWeight_pos _ _ _⟩

theorem separate (β : ℝ) (o : ↥Ω) (h : E ⊆ D) (z : ↥Ω → Circle) :
    Tube.weight β o E z * Tube.weight β o (D \ E) z = Tube.weight β o D z := by
  rw [weight β,weight β,weight β,← Real.mul_rpow ((good_weight betaChi o _).pos _).le
    ((good_weight betaChi o _).pos _).le,Door.weight_sdiff o h]

theorem local_weight (β : ℝ) (o : ↥Ω) (hD : D ⊆ internalBonds Ω)
    (h : ∀ e ∈ D, e.1 ∈ S ∧ target e ∈ S) :
    DependsOn (Tube.weight β o D) (region Ω S : Set ↥Ω) := by
  intro z w he
  rw [weight β,weight β,Door.weight_depends o hD h z w he]

theorem one_cut (β : ℝ) (o : ↥Ω) (hr : box r ⊆ Ω) :
    Tube.weight β o (Cut.edges (internalBonds Ω) r) =
      fun z => induced β o (box r) z * induced β o (Ω \ box r) z := by
  funext z
  rw [weight β,Cut.weight_edges o hr,induced_power β,induced_power β]
  exact Real.mul_rpow ((good_induced _ _ _).pos _).le ((good_induced _ _ _).pos _).le

theorem two_cut (β : ℝ) (o : ↥Ω) {s : ℕ} (hs : box s ⊆ Ω) (hrs : box r ⊆ box s) :
    Tube.weight β o (Cut.edges (Cut.edges (internalBonds Ω) s) r) =
      fun z => (induced β o (box r) z * induced β o (Ω \ box s) z) *
        induced β o (box s \ box r) z := by
  funext z
  rw [weight β,Visible.Wall.double_factor o hs hrs,
    induced_power β,induced_power β,induced_power β,
    ← Real.mul_rpow ((good_induced betaChi o _).pos _).le ((good_induced betaChi o _).pos _).le]
  exact Real.mul_rpow (mul_nonneg ((good_induced _ _ _).pos _).le
    ((good_induced _ _ _).pos _).le) ((good_induced _ _ _).pos _).le

theorem ratio (β : ℝ) (o : ↥Ω) (hr : 1 ≤ r) (hD : D ⊆ internalBonds Ω) :
    DependsOn (fun z => Tube.weight β o D z / Tube.weight β o (Cut.edges D r) z)
      (region Ω (Cut.boundary r) : Set ↥Ω) := by
  intro z w he
  simp only [weight β,← Real.div_rpow ((good_weight betaChi o _).pos _).le ((good_weight betaChi o _).pos _).le]
  exact congrArg (· ^ (β/betaChi)) (Cut.weight_ratio o hr hD he)

theorem double (β : ℝ) (o : ↥Ω) {s : ℕ} (hr : 1 ≤ r) (h : r+2 ≤ s)
    (D : Finset LatticeBond) (z : ↥Ω → Circle) :
    Tube.weight β o D z * Tube.weight β o (Cut.edges (Cut.edges D s) r) z =
      Tube.weight β o (Cut.edges D r) z * Tube.weight β o (Cut.edges D s) z := by
  simp only [weight β,← Real.mul_rpow ((good_weight betaChi o _).pos _).le ((good_weight betaChi o _).pos _).le]
  rw [Cut.weight_two o hr h]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Wall
end
