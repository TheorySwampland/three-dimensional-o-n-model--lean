module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Stress.Law
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Stress.Blur
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Response.Probe.Average
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Sums of the moving marks against windows. The marks become values of the
lattice field on smoothed windows, and their motion becomes the derivative
of one window with a minus sign. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Traction

open Critical NonGaussian MeasureTheory Filter QFTInfra.Foundation
open ConstructiveQFT.Model.Ising3D.ScalingLimit (TemperedField)
open Stress (position)
open Stress.Fixed (Observable)
open Stress.Fixed.Construction
open Stress.Fixed.Construction.Mesh
open Response (mesh)
open Response.Probe (profile compact_profile window compact_bump)
open OrderedPhase.Wick (axisDerivative)
open Equator.Trace.Source.Local.Report
open Equator.Trace.Source.Local.Report.External.Shell (drift)
open Selection.Observation.Estimate.Ward.Detector (point)
open Selection.Observation.Estimate.Discrete.Common.Stokes (probe)

variable {ν : Grid.Law} {S : LatticeFamily} {z : Spacing → Spacing} {b : Spacing} {f g : RealTest}

/-- One component of the lattice field in the unit `z`. -/
def field (S : LatticeFamily) (z : Spacing → Spacing) (b : Spacing) (c : Fin 2)
    (σ : SpinConfiguration 2) : TemperedField :=
  component (N := 2) c ((z b).val • S b σ)

theorem field_sum (hS : IsRawField S) (c : Fin 2) (σ : SpinConfiguration 2) (g : RealTest) :
    field S z b c σ g = ∑' a : Site, b.val^3 * (g (position b a) * ((z b).val * (σ a).val c)) := by
  have h := ((hS b).2 σ (componentTest c g)).mul_left (z b).val
  change (z b).val * S b σ (componentTest c g) = _
  rw [← h.tsum_eq]
  refine tsum_congr fun a => ?_
  have hi := inner_componentTest (N := 2) c g (fun i => b.val * (a i:ℝ)) (σ a).val
  refine (congrArg (fun t => (z b).val * (b.val^3 * 1 * t)) hi).trans ?_
  change _ = b.val^3 * (g (fun i => b.val * (a i:ℝ)) * _)
  ring

theorem signal_field (hS : IsRawField S) (h : ℝ) (y : Point 2) (c : Fin 2) (σ : SpinConfiguration 2) :
    External.signal z b h y c σ = field S z b c σ (SchwartzMap.compSubConstCLM ℝ y (profile b h)) := by
  rw [field_sum hS]
  refine tsum_congr fun a => ?_
  rw [External.color_zero]
  rfl

theorem moving_field (hS : IsRawField S) (h : ℝ) (y : Point 2) (d : Fin 3) (c : Fin 2)
    (σ : SpinConfiguration 2) : External.moving z b h y (0,d) c σ =
      -field S z b c σ (SchwartzMap.compSubConstCLM ℝ y (axisDerivative d (profile b h))) := by
  rw [field_sum hS]
  change (if (0:Fin 2) = 0 then Response.Probe.speed z b h d y else 0) (External.color c σ) = _
  rw [ite_eq_left rfl]
  refine congrArg Neg.neg (tsum_congr fun a => ?_)
  rw [External.color_zero]
  rfl

theorem field_blur (hf : HasCompactSupport ⇑f) (T : TemperedField) (g : RealTest) :
    ∑ x ∈ (finite_position_support b hf).toFinset, b.val^3 * f (position b x) *
      T (SchwartzMap.compSubConstCLM ℝ (position b x) g) = T (blur b f hf g) := by
  rw [blur,map_sum]
  exact Finset.sum_congr rfl fun x _ => (map_smul T _ _).symm

variable {m n : ℕ} {F : Fin m → RealTest} (hF : ∀ i, HasCompactSupport ⇑(F i))

/-- The weights of the marks. -/
def weigh (b : Spacing) (F : Fin m → RealTest) (x : Fin m → Site) : ℝ :=
  ∏ i, b.val^3 * F i (position b (x i))

/-- The sites on which the windows do not vanish. -/
def places (b : Spacing) (hF : ∀ i, HasCompactSupport ⇑(F i)) : Finset (Fin m → Site) :=
  Fintype.piFinset fun i => (finite_position_support b (hF i)).toFinset

/-- The product of the smoothed windows. -/
def word (S : LatticeFamily) (z : Spacing → Spacing) (h : ℝ) (b : Spacing)
    (hF : ∀ i, HasCompactSupport ⇑(F i)) (l : Fin m → Fin 2) : Observable :=
  fun σ => ∏ i, field S z b (l i) σ (blur b (F i) (hF i) (profile b h))

/-- The product with one window differentiated along its velocity. -/
def driven (S : LatticeFamily) (z : Spacing → Spacing) (h : ℝ) (b : Spacing)
    (hF : ∀ i, HasCompactSupport ⇑(F i)) (l : Fin m → Fin 2) (v : Fin m → Point 2) (k : Fin m) :
    Observable := fun σ =>
  field S z b (l k) σ (∑ d, v k d • blur b (F k) (hF k) (axisDerivative d (profile b h))) *
    ∏ i ∈ Finset.univ.erase k, field S z b (l i) σ (blur b (F i) (hF i) (profile b h))

theorem word_sum (hS : IsRawField S) (h : ℝ) (l : Fin m → Fin 2) (σ : SpinConfiguration 2) :
    ∑ x ∈ places (mesh n) hF, weigh (mesh n) F x * probe z n h l x σ =
      word S z h (mesh n) hF l σ := by
  unfold word places
  simp_rw [← field_blur (hF _)]
  rw [Finset.prod_univ_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.prod_mul_distrib]
  have h₁ : probe z n h l x σ =
      ∏ i, External.signal z (mesh n) h (position (mesh n) (x i)) (l i) σ := rfl
  rw [h₁]
  exact congrArg (_ * ·) (Finset.prod_congr rfl fun i _ =>
    signal_field hS h (position (mesh n) (x i)) (l i) σ)

theorem variation_sum (hS : IsRawField S) (h : ℝ) (l : Fin m → Fin 2) (v : Fin m → Point 2)
    (k : Fin m) (σ : SpinConfiguration 2) :
    ∑ x ∈ places (mesh n) hF, weigh (mesh n) F x *
      External.variation z (mesh n) h (point (mesh n) ∘ x) l v k σ =
        -driven S z h (mesh n) hF l v k σ := by
  classical
  let G (i : Fin m) (x : Site) : ℝ := (mesh n).val^3 * F i (position (mesh n) x) *
    if i = k then ∑ d, v k d * External.moving z (mesh n) h (position (mesh n) x) (0,d) (l k) σ
    else External.signal z (mesh n) h (position (mesh n) x) (l i) σ
  have h₁ (x : Fin m → Site) : weigh (mesh n) F x *
      External.variation z (mesh n) h (point (mesh n) ∘ x) l v k σ = ∏ i, G i (x i) := by
    rw [weigh,show (∏ i, G i (x i)) = (∏ i, (mesh n).val^3 * F i (position (mesh n) (x i))) *
      ∏ i, if i = k then ∑ d, v k d *
          External.moving z (mesh n) h (position (mesh n) (x i)) (0,d) (l k) σ
        else External.signal z (mesh n) h (position (mesh n) (x i)) (l i) σ from Finset.prod_mul_distrib]
    refine congrArg₂ (· * ·) rfl ?_
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ k),ite_eq_left rfl]
    refine congrArg₂ (· * ·) rfl (Finset.prod_congr rfl fun i hi => ?_)
    rw [ite_eq_right (Finset.ne_of_mem_erase hi)]
    rfl
  rw [Finset.sum_congr rfl fun x _ => h₁ x,places,← Finset.prod_univ_sum,
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ k),driven,← neg_mul]
  refine congrArg₂ (· * ·) ?_ (Finset.prod_congr rfl fun i hi => ?_)
  · simp only [G,ite_true,map_sum,map_smul,smul_eq_mul,← field_blur (hF k),Finset.mul_sum,
      moving_field hS]
    rw [Finset.sum_comm,← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun x _ => by ring
  simp only [G,ite_eq_right (Finset.ne_of_mem_erase hi),← field_blur (hF i),signal_field hS]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Traction
end
