module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Identify.Label
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Mobius.Dilate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Draw
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Heat.Homogeneous
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result

/-! The folded plain word uses a common axial unit. Its lattice value
is exactly the word on the correspondingly dilated mesh. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Identify

open Filter Network Critical NonGaussian
open QFTInfra.Foundation (Point Config radius)
open Equator.Rigid (Measured axialUnit normalizedKernel Growth)
open scoped Topology

variable {ν : Collision.State} {S : LatticeFamily} {p : RealTest} {Q : FieldLaw 2}
    {κ : Type*} {F : Flow.Frame κ} {n : ℕ} {x : Config 2 n}

/-- The lattice spacing measured in the unit of a leg. -/
def leg_mesh (a r : Spacing) : Spacing := Dilation.mesh ⟨r.val⁻¹,inv_pos.mpr r.property⟩ a

/-- Unweighted ordinary word, with an axial normalization for each leg. -/
def lattice (hν : IsFreeBoundaryState betaChi ν) (a : Spacing) (w : Flow.Family) : ℝ :=
  (∏ i, (axialUnit hν (leg_mesh a (w.2 i).pin.2.1)).val) *
    spinMoment ν (fun i => (w.2 i).pin.2.2) (fun i => Collision.cell a (w.2 i).center)

theorem cell_unit (a r : Spacing) (z : Point 2) :
    Collision.cell a (r.val • z) = Collision.cell (leg_mesh a r) z := by
  have he : Dilation.mesh r (leg_mesh a r) = a :=
    Subtype.ext (mul_inv_cancel_left₀ r.property.ne' _)
  have h := FirstZero.Heat.cell_dilation r (leg_mesh a r) z
  rwa [he] at h

theorem lattice_label (hν : IsFreeBoundaryState betaChi ν) (a : Spacing)
    (l : Fin n → Fin 2) (hn : n ≠ 0) (hx : Distant F x) :
    lattice hν a (label F l hn hx).val.val =
      (axialUnit hν (leg_mesh a (unit F l x))).val ^ n *
        spinMoment ν l (Collision.cell (leg_mesh a (unit F l x)) ∘ x) := by
  let r := unit F l x
  let r' : Spacing := ⟨r.val * 1,mul_pos r.property one_pos⟩
  have he : r' = r := Subtype.ext (mul_one _)
  change (∏ _i : Fin n, (axialUnit hν (leg_mesh a r')).val) *
      spinMoment ν l (fun i => Collision.cell a (r.val • x i)) = _
  rw [he,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  exact congrArg (fun y => _ * spinMoment ν l y) (funext fun i => cell_unit a r (x i))

theorem label_limit (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hw : Measured ν S p) {a : ℕ → Spacing} (ha : Vanishing a)
    (hl : Tendsto (fun j => law ν S (probeUnit ν S p) (a j)) atTop (𝓝 Q))
    (l : Fin n → Fin 2) (hn : n ≠ 0) (hx : Distant F x) :
    Tendsto (fun j => lattice hν (a j) (label F l hn hx).val.val)
      atTop (𝓝 (normalizedKernel Q n l x)) := by
  obtain ⟨_,hg⟩ := Growth.of_twist hν Current.bounded_twist
  have hQ : Q ∈ clusterLaws ν S p := ⟨a,ha,hl⟩
  let r := unit F l x
  have hb : Vanishing (fun j => leg_mesh (a j) r) := by
    have ht := ha.const_mul r.val⁻¹
    rwa [mul_zero] at ht
  have ht := Mobius.Table.dilate_law_of_fixed hν hS hp (hw.fixed hν hS hp hQ) ha hl
    ⟨r.val⁻¹,inv_pos.mpr r.property⟩
  have he := Equator.Magnetic.rounded_limit hb (Y := fun _ => x) tendsto_const_nhds
  exact (Equator.Rigid.axialUnit_kernel hν hS hp hb ht (hg.unit hν hS hp hQ)
    l (injective F hx) he).congr fun j => (lattice_label hν _ l hn hx).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Identify
end
