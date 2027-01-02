module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Site.Tail.Power
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Site.Power.Point
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Every fixed smooth product has all moments. One further shrinking smooth
window costs at most a linear factor in its inverse width. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.SiteData

open Critical Reference MeasureTheory Filter
open QFTInfra.Foundation (Point)
open Recovery.Letter Recovery.Layer.Match
open Recovery.Strong.Magnetic (info info_le)
open Letter.Packet.Field.Annulus (band within beyond)
open Letter.Packet.Field.Plane.Vertex (affine)
open Chain.Scale.Report.Gain.Joining
open Meet.Marker (Second)
open Meet.Calibration (square_eq second_of_norm)
open scoped Topology Classical

variable {μ : FieldLaw 2} {δ C : ℝ}
    {x y : Point 2} {r : Spacing} {R : ℝ}
    {f g : Field 2 → ℝ}

open Critical.Interaction (Kernel radius)
open Spherical Spherical.Cell
open Recovery.Letter.Restart.Symmetry (Group3 bits)
open Letter.Packet.Field (Inside Near FiniteReadout)
open Letter.Packet.Sensor (Approaches)

variable {K : Kernel 2} {G : Reference.Source}
    {A : Type} [Fintype A] {U W : Reader (A × Tag.Bits)} {ψ : RealTest} {i : Fin 2}
    {p c a b lo hi : ℝ} {ρ : Group3 →* Equiv.Perm A}
    (s : Data μ K δ) (hg : Reference.Generates G μ)

open Stress.Multiple.Expansion.Window (placeTest)
open Meet.Calibration (add multiply enlarge)

variable {Q : FieldLaw 2} {D σ ℓ L B : ℝ}

open Critical.Interaction (UnitTwoPoint)
open Recovery.Strong.Magnetic (info_mono)
open Stress.Fixed.Construction.Mesh.Root (embed)
open Network.Diagram (radius_triangle radius_distance_comm)
open Letter.Packet.Field.Annulus (pair)
variable {x' y' : Point 2} {R' : ℝ}

open Meet.Marker (word mix rest)
open Finset
open Real (sqrt)
variable {H : Field 2 → ℝ}

theorem moved_second {T : Field 2 → Field 2} (hT : MeasurePreserving T μ.toMeasure μ.toMeasure)
    (hm : Measurable f) (h : Second μ.toMeasure f C) : Second μ.toMeasure (f ∘ T) C := by
  have he := integral_map (μ := μ.toMeasure) hT.measurable.aemeasurable
    (show AEStronglyMeasurable (fun ω => f ω ^ 2) _ from
      (hm.pow_const 2).aestronglyMeasurable)
  rw [hT.map_eq] at he
  exact ⟨h.1.comp_measurePreserving hT,he.symm.trans_le h.2⟩

include s in
theorem spin_powers (ψ : RealTest) (i : Fin 2) : Powers μ.toMeasure (spin ψ i) := by
  refine ⟨(spin_continuous ψ i).measurable,fun k => ?_⟩
  apply (memLp_two_iff_integrable_sq ((spin_continuous ψ i).pow k).aestronglyMeasurable).mpr
  simp only [Pi.pow_apply,← pow_mul]
  simpa only [spin,Fin.prod_const] using s.products (k*2) (fun _ => componentTest (N := 2) i ψ)

include s in
theorem smooth_powers (ψ : RealTest) (x : Point 2) (D : ℝ) (r : Spacing) (i : Fin 2) :
    Powers μ.toMeasure (smooth ψ δ D x r i) :=
  (spin_powers s _ i).scale _

theorem linear_cost (hD : 0 < D) (hd : δ ≤ 1) (n : ℕ) :
    (D/(zoom n).val)^δ ≤ ((n:ℝ)+1) * D^δ := by
  have h₀ := zoom_pos n
  rw [Real.div_rpow hD.le h₀.le,div_eq_inv_mul,← Real.inv_rpow h₀.le]
  change (((n:ℝ)+1)⁻¹)⁻¹^δ * D^δ ≤ _
  rw [inv_inv]
  refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hD.le _)
  simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le
    (by simp : (1:ℝ) ≤ (n:ℝ)+1) hd

include s in
theorem extra_smooth (h : Powers μ.toMeasure H) (hψ : Pack.Probe Q ψ)
    (x : Point 2) (i : Fin 2) (hD : 0 < D) (hd : δ ≤ 1) :
    ∃ c ≥ (0:ℝ), ∀ n, Second μ.toMeasure (H * smooth ψ δ D x (zoom n) i) (((n:ℝ)+1)*c) := by
  let a := ‖(h.2 2).toLp _‖
  let v := spin ψ i
  have hv := spin_powers s ψ i
  let b := ‖(hv.2 2).toLp _‖
  have ha : 0 ≤ a := norm_nonneg _
  have hb : 0 ≤ b := norm_nonneg _
  have hm := probeMass_pos hψ
  refine ⟨(D^δ / probeMass ψ) * sqrt (a*b),by positivity,fun n => ?_⟩
  let T := affine δ x (zoom n)
  have hT : MeasurePreserving T μ.toMeasure μ.toMeasure := preserving s.covariance _ _
  have h₁ : Second μ.toMeasure ((v ∘ T)^2) b :=
    moved_second (f := v^2) (T := T) hT (hv.1.pow_const 2) (second_self (hv.2 2))
  have h₂ := product_second h.1 (hv.1.comp hT.measurable) ha hb (second_self (h.2 2)) h₁
  have hp := zoom_pos n
  have h₃ := second_scale h₂
    (by positivity : 0 ≤ (D/(zoom n).val)^δ / probeMass ψ) (by positivity)
  rw [smooth,spin_placed,mul_smul_comm]
  refine enlarge h₃ (by positivity) ?_
  exact (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (linear_cost hD hd n) hm.le)
    (Real.sqrt_nonneg _)).trans_eq (by ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.SiteData
end
