module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Center.Update.MotionRow
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Orbit.Insertion.Variation.Path.Gibbs

/-! The actual radial integral has the degree and velocity prescribed by the potential graph. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.LocalTest

open Filter Finset Meet Meet.Reading Meet.Reading.Orbit
open Meet.Reading.Orbit renaming weight → stageWeight
open scoped Topology Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {q : Letters A} {b : ℕ} {K : Channel b A} {hk : K.push q = q}

open MvPowerSeries Reference.Action Reference.Action.Series
open Letter Letter.Center Meet.Reading.Orbit.Insertion Meet.Reading.Orbit.Insertion.Variation
open Stress.Fixed.Construction.Mesh.Root.Block (width)

variable {ι : Type} [DecidableEq ι] {m : ℕ} {B : Channel (width m) A}
    {hB : B.push q = q} {e : Estimates hB} {hh : Homogeneous q}
    {T : Series ι (regular hB) → (ι →₀ ℕ) → Module.End ℝ (regular hB)}
    {h : Series ι (regular hB)} {h₀ : Series.term 0 h = 0} {i : Site}

theorem scale_radial (hz : Series.term 0 h = 0) (d : ι →₀ ℕ) :
    Radial d.degree (fun t => Series.term d (Center.scale t h)) := by
  simp only [Center.scale,term_linear,LinearMap.smul_apply,LinearMap.id_apply]
  by_cases hd : d = 0
  · rw [hd]
    simp only [hz,smul_zero]
    exact Radial.const _ _
  simpa only [pow_one] using Radial.power
    (show 1 ≤ d.degree by exact Nat.pos_of_ne_zero (mt (Finsupp.degree_eq_zero_iff d).mp hd)) (Series.term d h)

theorem path_radial (hz : Series.term 0 h = 0) (hd : ∀ j f,
    Radial j.degree (fun s => T (Center.scale s h) j f)) (L : Module.End ℝ (regular hB)) (d : ι →₀ ℕ) :
    Radial d.degree (fun t => Series.term d (pathUpdate T h L t)) := by
  simp only [pathUpdate,term_ofFn]
  refine Radial.sum _ fun a ha => ?_
  by_cases hu : a.1 = 0
  · simp only [hu,hz,map_zero]
    have hzz (s : ℝ) : Center.primitive a.2.degree (fun _ => (0 : regular hB)) s = 0 := by
      rw [Center.primitive,Quadrature.constant,smul_zero]
    exact (show Radial d.degree (Center.primitive a.2.degree (fun _ => (0 : regular hB))) by
      rw [funext hzz]
      exact Radial.const _ _)
  refine (hd a.2 (L (Series.term a.1 h))).primitive.mono ?_
  rw [← mem_antidiagonal.mp ha,map_add]
  exact Nat.succ_le_of_lt (lt_add_of_pos_left _ (Nat.pos_of_ne_zero
    (mt (Finsupp.degree_eq_zero_iff _).mp hu)))

theorem path_velocity (hd : ∀ j f,
    Radial j.degree (fun s => T (Center.scale s h) j f)) (L : Module.End ℝ (regular hB))
    (d : ι →₀ ℕ) (t : ℝ) :
    velocity (fun s => Series.term d (pathUpdate T h L s)) t = drift T h L t d := by
  let u := fun a : (ι →₀ ℕ) × (ι →₀ ℕ) =>
    Center.primitive a.2.degree (fun s => T (Center.scale s h) a.2 (L (Series.term a.1 h)))
  have hu (a) (ha : a ∈ antidiagonal d) : Radial (d.degree+1) (u a) := by
    apply ((hd _ _).primitive).mono
    rw [← mem_antidiagonal.mp ha,map_add]
    omega
  rw [drift]
  simp only [pathUpdate,term_ofFn]
  rw [Radial.velocity_sum _ (u := u) hu]
  exact sum_congr rfl fun a _ => (hd _ _).antiderivative _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.LocalTest
end
