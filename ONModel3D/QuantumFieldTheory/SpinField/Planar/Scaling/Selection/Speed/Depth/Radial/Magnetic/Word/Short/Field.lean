module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Short.Result
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Geometry.Point
import Mathlib.Tactic.Ring

/-! A wall word on the original grid uses the original lattice
sites and the actual unit at the short distance. The residual scalar
between the two units is exactly the coefficient adjustment. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Short

open Critical NonGaussian MeasureTheory Filter Stress.Fixed Network
open Equator.Rigid (axialUnit)
open Network.Eliminate (Label sampleMesh low pointVector realize)
open Network.Eliminate.Wall (Test Outer row channel)
open scoped Topology Ring
open Network.Eliminate.Origin (Middle)
open Network.Eliminate.Sample (Exterior)
open Letter.Packet.Field.Radial (System)
open Cut Network.Diagram Finset
open QFTInfra.Foundation (Point)
open Stress.Insertion.Radial (Word)
open Stress.Fixed.Construction.ContactGrid (spinWord)
open Cut.Lattice (wall atMark Covered)
open scoped Classical

variable {s : Shape} {κ : Type} [Fintype κ] {a b : ℝ}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} (hν : IsFreeBoundaryState betaChi ν)
    (R τ : Spacing) (T : ℝ) (B : ℕ) (x : Data s)
    (Δ : ℝ) (c : κ → Label a b →₀ ℝ) (d : κ → Exterior →₀ ℝ)

def mesh : Atom s → Spacing
  | .inl i => Identify.leg_mesh (spacing T) (x.1 i).2.1
  | .inr (i,j,_,_) => Identify.leg_mesh (atMark R T B x i j) τ

def rate (a : Spacing) : ℝ :=
  (axialUnit hν (Identify.leg_mesh a τ)).val / (axialUnit hν a).val

def factor : Atom s → ℝ
  | .inl _ => 1
  | .inr (i,j,_,_) => rate hν τ (atMark R T B x i j)

def field (u : Atom s) : Observable :=
  factor hν R τ T B x u • Lattice.field hν R T B x u

theorem field_bounded (u : Atom s) : IsBoundedObservable (field hν R τ T B x u) :=
  (Lattice.field_bounded hν R T B x u).smul _

theorem field_apply (u : Atom s) (σ : SpinConfiguration 2) :
    field hν R τ T B x u σ =
      (axialUnit hν (mesh R τ T B x u)).val * (σ (Geometry.site R T B x u)).val
        (Geometry.color x u) := by
  rw [field,Pi.smul_apply,smul_eq_mul,Geometry.field_apply]
  rcases u with i | ⟨i,j,p,k⟩
  · rw [factor,one_mul]
    rfl
  rw [factor,rate,Geometry.meshAt,← mul_assoc,
    div_mul_cancel₀ _ (axialUnit hν (atMark R T B x i j)).property.ne']
  rfl

theorem product (i : Chain s) (j : ℕ) (w : Word) (z : Fin w.length → Point 2)
    (σ : SpinConfiguration 2) :
    ((points i j w z).map (fun t => field hν R τ T B x t σ)).prod =
      rate hν τ (atMark R T B x i j)^w.length *
      spinWord (axialUnit hν) (atMark R T B x i j) w.label
        (Collision.cell (atMark R T B x i j) ∘ z)
        (StatisticalMechanics.shift (Tree.anchor T x (.inr i)) σ) := by
  rw [← Lattice.read_points hν R T B x i j w z σ,points,Multiset.map_map,Multiset.map_map]
  let X := fun l => Lattice.field hν R T B x (.inr (i,j,z l,w.label l)) σ
  change (∏ l, rate hν τ (atMark R T B x i j) * X l) = _ * ∏ l, X l
  rw [prod_mul_distrib,prod_const,card_univ,Fintype.card_fin]

omit [Fintype κ] in
theorem coefficient {u v : ℝ} (Y : κ → Label u v →₀ ℝ) (k : κ) (w : Label u v)
    (t : Spacing) : unitCoeff τ Δ Y k w * rate hν τ t ^ w.val.length =
      weighted (gain hν τ Δ t) (Y k) w := by
  change Y k w * ((τ.val^Δ)^w.val.length)⁻¹ *
    ((axialUnit hν (Identify.leg_mesh t τ)).val / (axialUnit hν t).val)^w.val.length =
    Y k w * ((axialUnit hν (Identify.leg_mesh t τ)).val /
      ((axialUnit hν t).val * τ.val^Δ))^w.val.length
  simp only [div_eq_mul_inv,mul_inv,mul_pow,inv_pow]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Short
end
