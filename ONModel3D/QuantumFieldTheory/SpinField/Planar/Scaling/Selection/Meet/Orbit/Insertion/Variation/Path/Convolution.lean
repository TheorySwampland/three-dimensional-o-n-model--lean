module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Orbit.Insertion.Variation.Algebra
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Center.Homotopy.Velocity
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Center.Update.Product

/-! Coefficientwise differentiation of the row product and the
radial degree bound for normalized finite readings. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Reading.Orbit.Insertion.Variation

open Reference Reference.LocalTest MeasureTheory Filter Finset
open Letter.Center
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open scoped Topology Classical ENNReal

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {q : Letters A} {r : ℕ} {K : Channel (width r) A} {hk : K.push q = q}
    {e : Estimates hk} {ι : Type*} [DecidableEq ι]

theorem convolve_velocity {u v : ℝ → Row ι hk}
    (hu : ∀ d, Radial d.degree (fun s => u s d))
    (hv : ∀ d, Radial d.degree (fun s => v s d)) (t : ℝ) (d : ι →₀ ℕ) :
    velocity (fun s => convolve (u s) (v s) d) t =
      convolve (fun a => velocity (fun s => u s a) t) (v t) d +
      convolve (u t) (fun a => velocity (fun s => v s a) t) d := by
  let p (a : (ι →₀ ℕ) × (ι →₀ ℕ)) (s : ℝ) := times (u s a.1) (v s a.2)
  have hp (a) (ha : a ∈ antidiagonal d) : Radial d.degree (p a) := by
    rw [← mem_antidiagonal.mp ha,map_add]
    exact (hu a.1).times (hv a.2)
  unfold convolve
  rw [Radial.velocity_sum (antidiagonal d) hp,← sum_add_distrib]
  exact sum_congr rfl fun a _ => (hu a.1).velocity_times (hv a.2) t

theorem radial_read {w : ℝ → Density ι e}
    (hw : ∀ d, Radial d.degree (fun s => (w s).entry d)) (S : Finset Site)
    (f : regular hk) (d : ι →₀ ℕ) :
    Radial d.degree (fun s => read (w s) S f d) := by
  induction d using WellFoundedLT.induction with
  | ind d ih =>
    simp_rw [recursion _ S f d]
    apply Radial.sub
    · have h := ((hw d).times (Radial.const 0 f)).map (finite_step e S)
      rw [Nat.add_zero] at h
      exact h
    refine Radial.sum (earlier d) (u := fun a s =>
      times (finite_step e S ((w s).entry a.1)) (read (w s) S f a.2)) ?_
    intro a ha
    obtain ⟨he,hl⟩ := earlier_mem ha
    have hb := ((hw a.1).map (finite_step e S)).times (ih _ hl)
    rw [← map_add,he] at hb
    exact hb

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Reading.Orbit.Insertion.Variation
