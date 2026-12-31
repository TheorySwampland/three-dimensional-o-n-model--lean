module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Menu.Stack
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Menu.Bend
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Graph.Relation
import Mathlib.Tactic.Positivity

/-! The pure magnetic part of a menu word realizes the rounded
and shrunken template. Both its unit and its position are
rescaled, but the leg unit used for compression is fixed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Menu

open Filter
open scoped Topology

open Critical Network Network.Flow
open Network.Flow.Slot (Mass Room Placement Local scale)
open QFTInfra.Foundation (Point radius)
open Stress.Fixed.Construction.Mesh.Root (embed nearest phase phase_mem)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open Stress.Fixed.Construction.Mesh.Height (embed_norm)
open Recovery.Layer.Match
open Letter.Period.Magnetic.Packing (Grid)
open Letter.Period.Magnetic.Placement (Layout)
open scoped Classical

variable {κ : Type} {F : Frame κ} {u γ r : ℝ} {η : Wide} {h : Room F u η γ}
    {m j n : ℕ}

open Finset
open Mobius.Table (push push_X)
open Critical.Interaction (Kernel)
variable {Δ a : ℝ} {K : Kernel 2} [Fintype κ] {k : Mobius.Table.Kit κ}
    {p : Flow.Pattern} (h : Room F u η γ) (c : Placement F u)

def unitFactor (F : Frame κ) (j n : ℕ) (Δ : ℝ) :=
  ((scale F j).val / (scale F n).val)^Δ

def pure (h : Room F u η γ) (c : Placement F u) (j n : ℕ) (Δ : ℝ) (i : Fin 2) :=
  unitFactor F j n Δ • Slot.point η (h.centerLeg c i)

def image (F : Frame κ) (r : ℝ) (j m : ℕ) (Δ : ℝ) :=
  push (bend r (scale F j).val m) (fun _ => (scale F j).val^Δ)

omit [Fintype κ] in
theorem match_image (s : Size F r j n) (hm : 8 ≤ m) (b : Fits F u r m j n p)
    (hp : ∀ i, QFTInfra.Foundation.radius (p.point i) < 1/2) :
    image F r j m Δ (p.product Δ F.ends.unit) =
      unitFactor F j n Δ ^ p.size • allLegs (fieldAt Δ) (assembled b h c).val := by
  have hu : unitFactor F j n Δ * ((scale F n).val * F.ends.unit.val)^Δ =
      F.ends.unit.val^Δ * (scale F j).val^Δ := by
    have hj := (scale F j).property
    have hn := (scale F n).property
    have hi := F.ends.unit.property
    rw [unitFactor,← Real.mul_rpow (div_pos hj hn).le (mul_pos hn hi).le,← mul_assoc,
      div_mul_cancel₀ _ hn.ne',Real.mul_rpow hj.le hi.le,mul_comm]
  rw [polynomial,image,Flow.Pattern.product,map_prod]
  have he := Finset.smul_prod (Finset.univ : Finset (Fin p.size)) (unitFactor F j n Δ)
    (fun i => (((scale F n).val * F.ends.unit.val)^Δ) •
      (MvPolynomial.X (p.color i,location r (scale F j).val m (p.point i)) : Mobius.Table))
  rw [card_univ,Fintype.card_fin] at he
  rw [he]
  refine prod_congr rfl fun i _ => ?_
  rw [fieldAt,map_smul,push_X,← MvPolynomial.smul_eq_C_mul,smul_smul,smul_smul,hu,
    s.location_eq hm (hp i)]

theorem word (s : Size F r j n) (hm : 8 ≤ m) (b : Fits F u r m j n p)
    (hp : ∀ i, QFTInfra.Foundation.radius (p.point i) < 1/2) :
    Graph.Related K Δ k a η (fun _ => True)
      (b.layout.product η h.fit.one h.upper (fun i => pure h c j n Δ (p.color i)))
      (image F r j m Δ (p.product Δ F.ends.unit)) := by
  have ho := ordinary b h c
  have hc : Flow.count (assembled b h c).val.2 = 0 := sum_eq_zero fun i _ => ho i
  unfold pure
  rw [(b.layout.product η h.fit.one h.upper).map_smul_univ
      (fun _ => unitFactor F j n Δ) (fun i => Slot.point η (h.centerLeg c (p.color i))),
    b.layout.product_point,prod_const,card_univ,Fintype.card_fin,match_image h c s hm b hp]
  apply Graph.Related.smul
  change Graph.Related _ _ _ _ _ _ (Slot.point η (assembled b h c)) _
  rw [← Calibration.High.atom_unmarked a η _ hc,← Graph.plain h.fit (assembled b h c).property.1 ho]
  exact .atom _ trivial

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Menu
end
