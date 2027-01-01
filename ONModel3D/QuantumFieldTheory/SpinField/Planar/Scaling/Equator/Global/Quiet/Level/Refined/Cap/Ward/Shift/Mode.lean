module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Ward.Shift.Transport

/-! Unit-radius specialization for the real magnetic mode chart. -/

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

theorem mode (hu : r.val + radius u ≤ 1) (v : space Q Δ) :
    Mode.translate s j hu v = transport s j u r Vertex.unit v :=
  (Interior.read_ball s Vertex.unit (Mode.insert s j hu v)).symm

theorem mode_pair (hu : r.val + radius u ≤ 1) {a : Word}
    (ha : Good (inverseShift a u)) (v : space Q Δ) :
    ⟪vector K₁ Δ a,Mode.translate s j hu v⟫ =
      ⟪act K₁ Δ a (1,u),flow K₁ Δ r.val v⟫ := by
  rw [mode]
  have hx : Vertex.unit.val⁻¹ • u = u := by change (1:ℝ)⁻¹ • u = u; rw [inv_one,one_smul]
  have ht : r.val / Vertex.unit.val = r.val := div_one _
  have hh : Good (inverseShift a (Vertex.unit.val⁻¹ • u)) := by rwa [hx]
  rw [pairing s j hu hh,hx,ht]

theorem mode_state (hu : r.val + radius u ≤ 1)
    (l : Fin n → Fin 2) (hx : Good x) (hy : Good (fun k => r.val • x k + u)) :
    Mode.translate s j hu (state K₁ Δ l x) =
      Stress.Insertion.Radial.energy Δ n r.val • state K₁ Δ l (fun k => r.val • x k + u) := by
  rw [mode]
  have hh : Good (fun k => (r.val/Vertex.unit.val) • x k + Vertex.unit.val⁻¹ • u) := by
    change Good (fun k => (r.val/1) • x k + (1:ℝ)⁻¹ • u)
    simpa only [div_one,inv_one,one_smul] using hy
  simpa only [Vertex.unit,div_one,inv_one,one_smul] using
    on_word s j (R := Vertex.unit) (u := u) (r := r) hu l hx hh

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Ward.Shift
end
