module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Ward.Shift.Small
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Mode.Shift
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Interior.Word
import Mathlib.Tactic.Linarith

/-! Read an inner sphere at an arbitrary offset in a larger sphere.
The formula on a magnetic word follows from the half-radius tests
before taking any closure. -/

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

def transport (u : Point 2) (r R : Spacing) : space Q Δ →L[ℝ] space Q Δ :=
  (Interior.read s R).comp (Vertex.chart s j u r).toContinuousLinearMap

theorem spacing (hu : r.val + radius u ≤ R.val) :
    UnitRadius (r.val / R.val) ∧ radius (R.val⁻¹ • u) ≤ 1 := by
  have hr : r.val ≤ R.val :=
    (le_add_of_nonneg_right (show 0 ≤ radius u from Real.sqrt_nonneg _)).trans hu
  refine ⟨⟨div_pos r.property R.property,(div_le_one R.property).mpr hr⟩,?_⟩
  rw [Stress.Geometry.radius_smul (inv_pos.mpr R.property).le,inv_mul_eq_div,
    div_le_one R.property]
  exact (le_add_of_nonneg_left r.property.le).trans hu

theorem pairing (hu : r.val + radius u ≤ R.val) {a : Word}
    (ha : Good (inverseShift a (R.val⁻¹ • u))) (v : space Q Δ) :
    ⟪vector K₁ Δ a,transport s j u r R v⟫ =
      ⟪act K₁ Δ a (1,R.val⁻¹ • u),flow K₁ Δ (r.val/R.val) v⟫ := by
  let t : Spacing := ⟨r.val / R.val,div_pos r.property R.property⟩
  have ht : t.val ≤ 1 := (spacing hu).1.2
  have he : r.val = R.val*t.val := (mul_div_cancel₀ _ R.property.ne').symm
  let X : Radial.interior Q 0 r := ⟨_,Vertex.chart_inside s 0 r j v⟩
  have hr := (div_le_one R.property).mp (spacing hu).1.2
  have hp := Interior.translate s R hr hu ha X
  have hh : Interior.shift s u X.val = Vertex.chart s j u r v := Mode.shifted s u r _
  have hy : Radial.inward s 0 r X = v := Vertex.chart_inward s 0 r j v
  dsimp only at hp
  rw [hh,Interior.read_nested s R he ht X,hy] at hp
  exact hp

theorem on_word (hu : r.val + radius u ≤ R.val)
    (l : Fin n → Fin 2) (hx : Good x)
    (hy : Good (fun k => (r.val/R.val) • x k + R.val⁻¹ • u)) :
    transport s j u r R (state K₁ Δ l x) =
      Stress.Insertion.Radial.energy Δ n (r.val/R.val) •
        state K₁ Δ l (fun k => (r.val/R.val) • x k + R.val⁻¹ • u) := by
  apply ext s
  intro m l' z hz hs
  let a := hz.word l'
  have hw : state K₁ Δ l' z = vector K₁ Δ a := (vector_eq_state K₁ Δ a).symm
  have ha : Good (inverseShift a (R.val⁻¹ • u)) := remote hz hs (spacing hu).2
  have ht := (spacing hu).1
  rw [hw,real_inner_comm (vector K₁ Δ a),pairing s j hu ha,
    flow_state s.geometry.conformal s.geometry.bounded ht _ hx,
    real_inner_smul_right,real_inner_smul_left,real_inner_comm (vector K₁ Δ a)]
  exact congrArg (Stress.Insertion.Radial.energy Δ n (r.val/R.val) * ·)
    (Interior.word_pair s.geometry.conformal ha l (hx.shrink ht.1 ht.2) hy).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Ward.Shift
end
