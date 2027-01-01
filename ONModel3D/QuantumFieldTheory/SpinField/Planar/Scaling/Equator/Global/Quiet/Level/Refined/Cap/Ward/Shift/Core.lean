module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Ward.Shift.Nudge
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Ward.Shift.Mode
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Conserved.Visibility.Result

/-! An interior translation followed by reading in the enclosing
sphere preserves the single-color magnetic sector. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Ward.Shift

open Critical Filter
open QFTInfra.Foundation (Point Config radius)
open QFTInfra.CFT (inversion)
open Equator.Rigid (normalizedKernel)
open Equator.Rigid.Special
open Selection.Letter.Packet.Field
open Selection.Letter.Packet.Field.Plane
open Uniqueness.Rank.Radial.Wall.Read (space)
open Stress.Insertion.Radial (Good Word state vector vector_eq_state flow flow_symm flow_state
  UnitRadius Band Eigen inner_vector_ext inv_radius inv_injective)
open Stress.Insertion.Radial.Compressed (act inverseShift)
open scoped Topology RealInnerProductSpace

variable {Q : FieldLaw 2} {Δ : ℝ} {n : ℕ} {x : Config 2 n} {r R : Spacing}
    (s : Radial.System Q Δ) (j : Vertex.Joint Q) {v y : space Q Δ} {u : Point 2}
local notation "K₁" => Stress.magneticExtension (normalizedKernel Q)

open Conserved.Visibility (monochrome)
open NonGaussian (betaChi)

theorem monochrome_word (hu : r.val + radius u ≤ R.val) (hx : Good x) :
    transport s j u r R (state K₁ Δ (fun _ : Fin n => 0) x) ∈ monochrome Q Δ := by
  let l : Fin n → Fin 2 := fun _ => 0
  have ht : Tendsto (fun t : ℝ => t • x) (𝓝[<] 1) (𝓝 x) := by
    have hc : Continuous (fun t : ℝ => t • x) := continuous_id.smul continuous_const
    simpa only [one_smul] using (hc.tendsto 1).mono_left
      (nhdsWithin_le_nhds (s := Set.Iio (1:ℝ)))
  have hd := (Stress.Insertion.Radial.state_deriv s.geometry.conformal l hx).continuousAt
  have he := (transport s j u r R).continuous.continuousAt.tendsto.comp (hd.tendsto.comp ht)
  refine (Conserved.Visibility.closed Q Δ).mem_of_tendsto he ?_
  filter_upwards [nudge hu hx] with t h
  rw [Function.comp_apply,Function.comp_apply,on_word s j hu l h.1 h.2]
  exact Submodule.smul_mem _ _ (Conserved.Visibility.point _)

theorem monochrome_map (hu : r.val + radius u ≤ R.val) (hv : v ∈ monochrome Q Δ) :
    transport s j u r R v ∈ monochrome Q Δ := by
  let U := (monochrome Q Δ).comap (transport s j u r R).toLinearMap
  have hc : IsClosed (U : Set (space Q Δ)) :=
    (Conserved.Visibility.closed Q Δ).preimage (transport s j u r R).continuous
  suffices he : monochrome Q Δ ≤ U from he hv
  refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_) hc
  rintro _ ⟨n,x,hx,rfl⟩
  exact monochrome_word s j hu hx

variable {c : ℝ} {ν : Collision.State} {S : LatticeFamily} {p : RealTest}

theorem core (a : Scalar.Law Q c Δ) (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν S p)
    (hu : r.val + radius u ≤ 1) (hv : v ∈ Mode.core s c) :
    Mode.translate s j hu v ∈ Mode.core s c := by
  rw [mode]
  rw [Conserved.Visibility.core s j a hν hS hp hQ] at hv ⊢
  exact monochrome_map s j (R := Vertex.unit) hu hv

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Ward.Shift
end
