module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Upper
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Energy
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Smooth
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Standard
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Cost
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Twist.Main
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The lattice field at logarithmic length t in the smooth unit. The
unit of the block spin and the magnetization of an aligned box are
comparable to the smooth unit with constants independent of t. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile

open Critical NonGaussian MeasureTheory Filter Set Real
open NonGaussian.Threshold (axial boxDensity boxSum_pos)
open StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Stress.Fixed Stress.Fixed.Gap
open Stress.Fixed.Construction.Response (mesh mesh_val)
open Scaling.Thermal.Dose (arm)
open Collision (Window UnitFn)
open Sphere
open Sphere.Probe (transverse mean zero_window)
open Sphere.Probe.Box (weights weights_nonneg pair_limit)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}

def fieldUnit (ν : ProbabilityMeasure (SpinConfiguration 2)) (t : ℝ) : UnitFn :=
  fun _ => ⟨(amp ν t)⁻¹,inv_pos.mpr (amp_pos ν t)⟩

/-- The normalized lattice field whose unit of length has width t sites. -/
def actual (ν : ProbabilityMeasure (SpinConfiguration 2)) (S : LatticeFamily) (t : ℝ) : FieldLaw 2 :=
  law ν S (fieldUnit ν t) (mesh (width t))

/-- The sum of a test over the lattice points, times the cell volume. -/
def Count (t : ℝ) (f : RealTest) (m : ℝ) : Prop :=
  ∀ z : UnitFn, Mass z (width t) f (m * (z (mesh (width t))).val)

theorem scale_eq (ν : ProbabilityMeasure (SpinConfiguration 2)) (t : ℝ) :
    Report.scale (fieldUnit ν t) (width t) = ((width t : ℝ)^3)⁻¹ * (amp ν t)⁻¹ := by
  rw [Report.scale,mesh_val (width_pos t),inv_pow]
  rfl

private theorem unit_eq (hν : IsFreeBoundaryState betaChi ν) (t : ℝ) :
    (Report.unit ν (width t) * Report.scale (fieldUnit ν t) (width t))^2 =
      boxDensity ν (width t) / amp ν t^2 := by
  have hn : (0:ℝ) < width t := Nat.cast_pos.mpr (width_pos t)
  have ha := amp_pos ν t
  have hx := boxSum_pos hν (width t)
  rw [mul_pow,Report.unit,sq_sqrt (by positivity),scale_eq,boxDensity]
  field_simp

private theorem density_bounds (hν : IsFreeBoundaryState betaChi ν) :
    ∃ l u : ℝ, 0 < l ∧ 0 < u ∧ ∀ t, l ≤ boxDensity ν (width t) / amp ν t^2 ∧
      boxDensity ν (width t) / amp ν t^2 ≤ u := by
  obtain ⟨_,hg⟩ := Rigid.Growth.of_twist hν Current.bounded_twist
  obtain ⟨c,hc,h⟩ := hg.anchor
  obtain ⟨C,hC,hb⟩ := smooth_bump hν
  have hD := Critical.pointDecayConstant_pos
  refine ⟨2*exp (-C)/Critical.pointDecayConstant,2*exp C/c,by positivity,by positivity,fun t => ?_⟩
  have hn := width_pos t
  have hd : 0 < boxDensity ν (width t) := div_pos (boxSum_pos hν _) (by positivity)
  have h₁ := h _ hn
  have hx : 0 < axial ν (width t) := (mul_pos hc hd).trans_le h₁
  have h₂ : axial ν (width t) ≤ Critical.pointDecayConstant * boxDensity ν (width t) := by
    rw [boxDensity,← mul_div_assoc]
    exact Threshold.axial_upper hν hn
  have hs := abs_le.mp (hb t)
  have he : amp ν t^2 = exp (smooth ν bump t) := by
    rw [amp,← exp_natCast_mul]
    congr 1
    push_cast
    ring
  have hl : exp (level ν t) = axial ν (width t)/2 := exp_log (by positivity)
  have hlow : exp (-C) * (axial ν (width t)/2) ≤ amp ν t^2 := by
    rw [he,← hl,← exp_add,exp_le_exp]
    linarith only [hs.1]
  have hup : amp ν t^2 ≤ exp C * (axial ν (width t)/2) := by
    rw [he,← hl,← exp_add,exp_le_exp]
    linarith only [hs.2]
  have ha := pow_pos (amp_pos ν t) 2
  constructor
  · rw [div_le_div_iff₀ hD ha]
    calc
      _ ≤ 2*exp (-C) * (exp C * (axial ν (width t)/2)) :=
        mul_le_mul_of_nonneg_left hup (by positivity)
      _ = axial ν (width t) := by rw [exp_neg]; field_simp
      _ ≤ _ := h₂.trans_eq (mul_comm _ _)
  · rw [div_le_div_iff₀ ha hc]
    calc
      _ = c * boxDensity ν (width t) := mul_comm _ _
      _ ≤ axial ν (width t) := h₁
      _ = 2*exp C * (exp (-C) * (axial ν (width t)/2)) := by rw [exp_neg]; field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hlow (by positivity)

/-- The block spin at the reference width is of order one in the smooth unit. -/
theorem grid (hν : IsFreeBoundaryState betaChi ν) :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ t,
      (Report.unit ν (width t))⁻¹ ≤ L * Report.scale (fieldUnit ν t) (width t) ∧
      Report.scale (fieldUnit ν t) (width t) ≤ L / Report.unit ν (width t) ∧
      Report.unit ν (width t) / (width t : ℝ)^3 * (amp ν t)⁻¹ ≤ L := by
  obtain ⟨l,u,hl,hu,h⟩ := density_bounds hν
  refine ⟨max 1 (max (√l)⁻¹ (√u)),le_max_left ..,fun t => ?_⟩
  let x := Report.unit ν (width t)
  let y := Report.scale (fieldUnit ν t) (width t)
  have hx : 0 < x := Report.unit_pos hν (width_pos t)
  have hy : 0 < y := Report.scale_pos _ _
  have he : (x*y)^2 = boxDensity ν (width t) / amp ν t^2 := unit_eq hν t
  have h₁ : √l ≤ x*y := sqrt_le_iff.mpr ⟨(mul_pos hx hy).le,(h t).1.trans_eq he.symm⟩
  have h₂ : x*y ≤ √u := le_sqrt_of_sq_le (he.trans_le (h t).2)
  have h₃ : x*y ≤ max 1 (max (√l)⁻¹ (√u)) :=
    h₂.trans ((le_max_right ..).trans (le_max_right ..))
  have hsl := sqrt_pos.mpr hl
  refine ⟨?_,?_,?_⟩
  · rw [inv_le_iff_one_le_mul₀ hx,mul_assoc,mul_comm y]
    calc
      1 = (√l)⁻¹ * √l := (inv_mul_cancel₀ hsl.ne').symm
      _ ≤ _ := mul_le_mul ((le_max_left ..).trans (le_max_right ..)) h₁ hsl.le
        (zero_le_one.trans (le_max_left ..))
  · rw [le_div_iff₀ hx,mul_comm]
    exact h₃
  · refine Eq.trans_le ?_ h₃
    dsimp only [y]
    rw [scale_eq,div_eq_mul_inv,mul_assoc]

theorem arm_bound (hν : IsFreeBoundaryState betaChi ν) :
    ∃ L : ℝ, 0 < L ∧ ∃ N₀ : ℕ, ∀ t, N₀ ≤ width t →
      arm betaChi (box (width t)) 0 * (amp ν t)⁻¹ ≤ L := by
  obtain ⟨_,hD,hc⟩ := Construction.WallGate.cost_inner Current.bounded_twist
  obtain ⟨C,hC,he⟩ := Scaling.Thermal.Dose.oneArm_of_cost hν hD (eventually_atTop.2 ⟨2,hc⟩)
  obtain ⟨L,hL,hg⟩ := grid hν
  obtain ⟨M,hM⟩ := eventually_atTop.mp he
  refine ⟨√C*L,mul_pos (sqrt_pos.mpr hC) (zero_lt_one.trans_le hL),M,fun t ht => ?_⟩
  have h := Screen.Dose.arm_unit hν (width_pos t) hC.le (hM _ ht)
  calc
    _ ≤ √C * Report.unit ν (width t) / (width t : ℝ)^3 * (amp ν t)⁻¹ :=
      mul_le_mul_of_nonneg_right h (inv_nonneg.mpr (amp_pos ν t).le)
    _ = √C * (Report.unit ν (width t) / (width t : ℝ)^3 * (amp ν t)⁻¹) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (hg t).2.2 (sqrt_nonneg _)

/-- Zero-field energy of a source with a tail of fourth order. -/
theorem tail_energy (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) :
    ∃ C : ℝ, 0 < C ∧ ∀ (t : ℝ) {b : RealTest} {A : ℝ} {l : ℕ}, Window b → 0 ≤ A → 0 < l →
      (∀ x, b x ≤ A * ((1+‖x‖/l)^4)⁻¹) → transverse (actual ν S t) 0 b b ≤ C * A^2 * (l:ℝ)^5 := by
  obtain ⟨C,hC,h⟩ := energy hν
  obtain ⟨L,hL,hg⟩ := grid hν
  have hL' := zero_lt_one.trans_le hL
  refine ⟨C*L^2,by positivity,fun t b A l hb hA hl hx => ?_⟩
  let z := fieldUnit ν t
  let N := width t
  have hN : 0 < N := width_pos t
  have hN' : (0:ℝ) < N := Nat.cast_pos.mpr hN
  have hs : 0 < Report.scale z N := Report.scale_pos z N
  have hu := Report.unit_pos hν hN
  refine le_of_tendsto (pair_limit hν hS z (mesh N) zero_window hb hb) ?_
  filter_upwards [eventually_ge_atTop ({0} : Finset Site)] with Ω h₀
  have hz : weights z (mesh N) Ω 0 = 0 := by funext i; simp [weights]
  rw [hz]
  refine (h (l := l) ⟨0,h₀ (Finset.mem_singleton_self _)⟩ hN hl (weights_nonneg z (mesh N) Ω hb)
    (mul_nonneg hs.le hA) fun i => ?_).trans ?_
  · have hn : ‖OrderedPhase.samplePoint (inverseMesh (mesh N)) i.val‖ = ‖i.val‖/N := by
      rw [samplePoint_inverseMesh]
      refine (norm_sample_site (mesh N) i.val).trans ?_
      rw [mesh_val hN,div_eq_inv_mul]
    have hi := hx (OrderedPhase.samplePoint (inverseMesh (mesh N)) i.val)
    rw [hn,div_div,mul_comm (N:ℝ)] at hi
    push_cast
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hi hs.le
  · have hp : Report.scale z N * Report.unit ν N ≤ L := (le_div_iff₀ hu).mp (hg t).2.1
    calc
      _ = C*A^2*(l:ℝ)^5 * (Report.scale z N * Report.unit ν N)^2 := by ring
      _ ≤ C*A^2*(l:ℝ)^5 * L^2 := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) hp 2) (by positivity)
      _ = _ := by ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile
end
