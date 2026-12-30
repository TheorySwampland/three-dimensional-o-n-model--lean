module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Read.Turn.Profile
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Read.Turn.Root
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Read.Local
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Transformation.Similarity.Rigid
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Reconstruction

/-! The finite dimensional law of the report table for a turned public frame.
It is the law of the first table after the change of the velocity labels. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Read.Turn

open Critical Filter MeasureTheory Matrix
open QFTInfra.Foundation StatisticalMechanics.PhaseDiagram
open Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Mesh
open Stress.Shear.Net.Law Stress.Shear.Net.Law.Limit

variable {S : LatticeFamily} {P : FieldLaw 2} {O : Stress.Tensor} {g₀ : SpinGroup 3}

theorem flip_orthogonal (hO : Oᵀ * O = 1) : Oᵀᵀ * Oᵀ = 1 := by
  rw [transpose_transpose]
  exact mul_eq_one_comm.mp hO

theorem turned_component (hO : Oᵀ * O = 1) (j : Fin 2) (f : RealTest) :
    componentTest (N := 2) j (turned O hO f) =
      Transformation.Similarity.rigid Oᵀ (flip_orthogonal hO) 0 (componentTest j f) := by
  apply SchwartzMap.ext
  intro x
  rw [Transformation.Similarity.rigid_apply,add_zero]
  rfl

theorem project_turn {D : Type} [Fintype D] (hS : IsRawField S) (hP : P ∈ family S)
    (hO : Oᵀ * O = 1) (l : D → Fin 2) (f : D → RealTest) :
    project P l (fun i => turned O hO (f i)) = project P l f := by
  obtain ⟨M,W,hr⟩ := family_reconstructs hS hP
  let T (ω : Field 2) : Field 2 :=
    ω.comp (Transformation.Similarity.rigid Oᵀ (flip_orthogonal hO) 0)
  have hT : Continuous T :=
    ((Transformation.Similarity.rigid Oᵀ (flip_orthogonal hO) 0).precomp ℝ).continuous
  have hl : P.map T = P :=
    Transformation.Similarity.rigid_law Oᵀ (flip_orthogonal hO) 0 (family_regularLaw hS hP) hr
  have hv : vector l (fun i => turned O hO (f i)) = vector l f ∘ T := by
    funext ω i
    exact congrArg ω (turned_component hO (l i) (f i))
  apply Subtype.ext
  change P.toMeasure.map _ = P.toMeasure.map _
  rw [hv,← Measure.map_map (continuous_vector l f).measurable hT.measurable]
  exact congrArg (fun μ : FieldLaw 2 => μ.toMeasure.map (vector l f)) hl

variable (W : Grid.Window) (H : Grid.Marks) (k : ℕ) (hk : 1 ≤ (k:ℝ)) (M Δ : ℝ) (a : Spacing)

private theorem back (hO : Oᵀ * O = 1) (x : Point 2) : O *ᵥ (Oᵀ *ᵥ x) = x := by
  rw [mulVec_mulVec,mul_eq_one_comm.mp hO,one_mulVec]

theorem test_value (hO : Oᵀ * O = 1) (h₀ : ∀ x, Grid.turn g₀ x = O *ᵥ x) (g : SpinGroup 3)
    (u : ℝ) (i : Site) :
    Sensor.sample W k hk (g₀ * g) u none Δ a (Sensor.position k a 0 (g₀ * g) i) =
      turned O hO (Sensor.sample W k hk g u none Δ a (Sensor.position k a 0 g i)) := by
  apply SchwartzMap.ext
  intro x
  rw [← back hO x,turned_apply]
  exact sample_value W k hk Δ a h₀ g u i _

theorem test_velocity (hO : Oᵀ * O = 1) (h₀ : ∀ x, Grid.turn g₀ x = O *ᵥ x) (g : SpinGroup 3)
    (u : ℝ) (d : Chain.Label) (i : Site) :
    Sensor.sample W k hk (g₀ * g) u (some d) Δ a (Sensor.position k a 0 (g₀ * g) i) =
      ∑ b, label O d b •
        turned O hO (Sensor.sample W k hk g u (some b) Δ a (Sensor.position k a 0 g i)) := by
  apply SchwartzMap.ext
  intro x
  rw [_root_.sum_apply,← back hO x]
  simp only [_root_.smul_apply,turned_apply,smul_eq_mul]
  exact sample_velocity W k hk Δ a hO h₀ g u d i _

private theorem component_sum {ι : Type*} [Fintype ι] (φ : Field 2) (j : Fin 2) (r : ι → ℝ)
    (f : ι → RealTest) : φ (componentTest j (∑ b, r b • f b)) =
      ∑ b, r b * φ (componentTest j (f b)) := by
  unfold componentTest
  rw [map_sum,map_sum]
  exact Finset.sum_congr rfl fun b _ => by rw [map_smul,map_smul,smul_eq_mul]

/-- All readings of the turned design, as a linear image of moved tests. -/
theorem vector_act (hO : Oᵀ * O = 1) (h₀ : ∀ x, Grid.turn g₀ x = O *ᵥ x)
    (ω : Grid.Net.Public H) (c : ℝ) (φ : Field 2) :
    vector color (tests W H k hk M Δ a (act H g₀ ω) blank c 0) φ =
      lift (label O) (vector color
        (fun i => turned O hO (tests W H k hk M Δ a ω blank c 0 i)) φ) := by
  funext y
  rcases y with ⟨i,_ | d,j⟩ | j
  · exact congrArg (fun f => φ (componentTest j f))
      (test_value (window W c) k hk Δ a hO h₀ ω.2.1 (H.height ω.2.2 i) i)
  · exact (congrArg (fun f => φ (componentTest j f))
      (test_velocity (window W c) k hk Δ a hO h₀ ω.2.1 (H.height ω.2.2 i) d i)).trans
        (component_sum φ j _ _)
  · have h : tests W H k hk M Δ a ω blank c 0 (.inr j) = 0 := by fin_cases j <;> rfl
    have h' : tests W H k hk M Δ a (act H g₀ ω) blank c 0 (.inr j) = 0 := by fin_cases j <;> rfl
    change φ (componentTest 0 (tests W H k hk M Δ a (act H g₀ ω) blank c 0 (.inr j))) =
      φ (componentTest 0 (turned O hO (tests W H k hk M Δ a ω blank c 0 (.inr j))))
    rw [h,h',turned,map_zero]

theorem project_act (hS : IsRawField S) (hP : P ∈ family S) (hO : Oᵀ * O = 1)
    (h₀ : ∀ x, Grid.turn g₀ x = O *ᵥ x) (ω : Grid.Net.Public H) (c : ℝ) :
    project P color (tests W H k hk M Δ a (act H g₀ ω) blank c 0) =
      lifted (label O) (project P color (tests W H k hk M Δ a ω blank c 0)) := by
  rw [← project_turn hS hP hO color (tests W H k hk M Δ a ω blank c 0)]
  apply Subtype.ext
  change P.toMeasure.map _ = (P.toMeasure.map _).map _
  rw [Measure.map_map (lift_continuous _).measurable (continuous_vector _ _).measurable]
  exact congrArg (P.toMeasure.map ·) (funext fun φ => vector_act W H k hk M Δ a hO h₀ ω c φ)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Read.Turn
end
