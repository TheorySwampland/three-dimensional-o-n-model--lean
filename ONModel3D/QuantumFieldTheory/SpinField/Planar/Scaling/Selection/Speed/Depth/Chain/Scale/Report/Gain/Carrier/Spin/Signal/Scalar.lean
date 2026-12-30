module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Actual.Raw
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Actual.Template
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Annulus.Bounded
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Actual.Vacuum

/-! Apply the same cubic average to a magnetic reading and to its
sampled version. The constant in the centered limit is obtained by
pairing with the vacuum. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Signal

open Filter Finset MeasureTheory Critical Stress NonGaussian
open Equator.Rigid (normalizedLaw normalizedKernel axialUnit)
open Selection.Network.Height
open Selection.Network.Height.Window (readings synth_basis)
open Selection.Network.Eliminate (low sampleMesh sampleMesh_val)
open Selection.Letter.Packet.Field Selection.Letter.Packet.Field.Plane.Vertex
open Selection.Letter.Packet.Field.Plane (chamber)
open Selection.Letter.Packet.Field.Annulus.Symmetry (average average_apply)
open Uniqueness.Rank.Radial.Wall.Read (space)
open Stress.Shear.Positive (vacuum)
open Recursion.Hop (evenColumn evenColumn_apply)
open Recovery.Letter.Restart.Symmetry (Group3)
open scoped Classical Topology RealInnerProductSpace

local notation "Ω" => SpinConfiguration 2

variable {ν : ProbabilityMeasure Ω} {Q : FieldLaw 2} {Δ p : ℝ} {S : LatticeFamily} {R c : Spacing}
    {i : ℕ → ℕ} {I : Type} [Fintype I] (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (s : Radial.System Q Δ) (ho : Interaction.OrthogonalLaw (normalizedLaw Q))
    (e : OrthonormalBasis I ℝ (low Q Δ p)) (F : I → readings (chamber 0 c))

local notation "v₀" => vacuum (normalizedKernel Q) Δ

open Meet.Restart.Tagged.Omit (transform spatial internal)
open Selection.Letter.Packet.Field.Annulus.Symmetry (transform_info radius_point)
open Recovery.Strong.Mesh (field)

def wall (hc : c.val ≤ R.val) : readings (chamber 0 c) →ₗ[ℝ] space Q Δ :=
  (Radial.inward s 0 R).toLinearMap.comp ((Window.ambient Q _).codRestrict _
    fun X => ((wallLocal hc X).vector s).property)

theorem wall_apply (hc : c.val ≤ R.val) (X : readings (chamber 0 c)) :
    wall s hc X = (wallLocal hc X).read s := rfl

def turned (g : Group3) (X : readings (chamber 0 c)) : readings (chamber 0 c) := by
  refine ⟨X.val ∘ transform g,X.property.1.comp (transform_info g ?_),?_,?_⟩
  · intro x hx
    simpa only [chamber,Set.mem_ofPred_eq,sub_zero,radius_point] using hx
  · obtain ⟨B,hB⟩ := X.property.2.1
    exact ⟨B,fun ω => hB _⟩
  · intro Ξ _ ρ _ Y Z hY hZ ht
    have hm := Annulus.measurable_transform g
    exact X.property.2.2 Ξ ρ (fun n => transform g ∘ Y n) (transform g ∘ Z)
      (fun n => hm.comp (hY n)) (hm.comp hZ) (fun f => ht (spatial g.1 (internal g.2 f)))

def symmetric (X : readings (chamber 0 c)) : readings (chamber 0 c) :=
  (Fintype.card Group3:ℝ)⁻¹ • ∑ g, turned g X

theorem symmetric_read (hc : c.val ≤ R.val) (X : readings (chamber 0 c)) :
    wall s hc (symmetric X) = average s ho (wall s hc X) := by
  rw [symmetric,map_smul,map_sum,average_apply]
  exact congrArg (_ • ·) (sum_congr rfl fun g _ => (wallLocal hc X).read_transform s ho g)

def centerValue (hc : c.val ≤ R.val) (X : readings (chamber 0 c)) :=
  ⟪v₀,wall s hc (symmetric X)⟫

def constant (c : Spacing) : readings (chamber 0 c) :=
  ⟨fun _ => 1,measurable_const,⟨1,fun _ => (abs_one : |(1:ℝ)| = 1).le⟩,by
    intro Ξ _ ρ _ Y Z _ _ _
    simp⟩

def centered (hc : c.val ≤ R.val) (X : readings (chamber 0 c)) : readings (chamber 0 c) :=
  symmetric X - centerValue s hc X • constant c

theorem centered_val (hc : c.val ≤ R.val) (X : readings (chamber 0 c)) (ω : Field 2) :
    (centered s hc X).val ω = (symmetric X).val ω - centerValue s hc X := by
  change (symmetric X).val ω - centerValue s hc X * 1 = _
  rw [mul_one]

theorem centered_read (hc : c.val ≤ R.val) (j : I) :
    wall s hc (centered s hc (F j)) = evenColumn s ho v₀ (wallMap s e hc F) (e j) := by
  have h : wall s hc (constant c) = v₀ := Spin.one_read s R
  rw [centered,map_sub,map_smul,h,centerValue,symmetric_read s ho,evenColumn_apply,wallMap,
    synth_basis,wall_apply]

theorem symmetric_inside (hc : c.val ≤ R.val) {n : ℕ} (hn : 0 < n) (X : readings (chamber 0 c)) :
    (Window.inside hS (axialUnit hν) (sampleMesh R n) n (symmetric X)).val =
      mean turn (Window.inside hS (axialUnit hν) (sampleMesh R n) n X).val := by
  have h : c.val ≤ (sampleMesh R n).val*n := by
    rwa [sampleMesh_val R hn,div_mul_cancel₀ _ (Nat.cast_pos.mpr hn).ne']
  rw [Window.inside_val hS _ h,Window.inside_val hS _ h]
  funext σ
  simp only [mean,symmetric,Submodule.coe_smul_of_tower,Submodule.coe_sum,Pi.smul_apply,smul_eq_mul,
    Finset.sum_apply,Function.comp_apply]
  refine congrArg ((Fintype.card Group3:ℝ)⁻¹ * ·) ?_
  exact Fintype.sum_equiv (Equiv.inv Group3) _ _ fun g => by
    change _ = X.val (field S (axialUnit hν) _ (turn g⁻¹ σ))
    rw [field_turn hS]
    rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Signal
end
