module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Orbit.Insertion.Variation.Path.Gibbs
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Center.Update.Velocity

/-! The velocity of each limiting Gibbs posterior coefficient is a
spatial sum of conditional covariances. Each antidiagonal summand is
absolutely summable in every weighted layer norm, by the full and
punctured covariance theorems. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Reading.Orbit.Insertion.Variation

open Reference Reference.LocalTest MeasureTheory Filter Finset
open Recovery.Layer.Band
open Recovery.Letter (Word)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open scoped Topology Classical ENNReal

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {q : Letters A} {r : ℕ} {K : Channel (width r) A} {hk : K.push q = q}
    {e : Estimates hk} {n j k N : ℕ}

open Recovery.Layer.Band.Tree (combine)
open Restart.Layer (potential potential_zero)

open Letter.Center
open Restart.Layer (potentialMap shiftMap)

variable {ι : Type*} [DecidableEq ι]
variable [Fintype ι] {h : ℝ → Row ι hk} {J : ℕ → Finset Site}
    {T : ℝ → (ι →₀ ℕ) → Module.End ℝ (regular hk)}

theorem weights_velocity (e : Estimates hk) (h₀ : ∀ s, h s 0 = 0)
    (hr : ∀ a, Radial a.degree (fun s => h s a)) (t : ℝ) (n : ℕ) (d : ι →₀ ℕ) :
    velocity (fun s => (finiteWeights e (h s) (h₀ s) n).entry d) t =
      convolve (fun b => potential hk n (velocity (fun s => h s b) t))
        (finiteWeights e (h t) (h₀ t) n).entry d := by
  let H : ℝ → Row ι hk := fun s a => potential hk n (h s a)
  have hz (s) : H s 0 = 0 := by unfold H; rw [h₀,potential_zero]
  have hv (b) : velocity (fun s => H s b) t = potential hk n (velocity (fun s => h s b) t) :=
    (hr b).velocity_map (potentialMap hk n) t
  have hm := boltzmann_velocity e H hz (fun a => (hr a).map (potentialMap hk n)) d t
  simp_rw [hv] at hm
  exact hm

theorem velocity_full (he : Screen e) (hh : Homogeneous q)
    (h₀ : ∀ s, h s 0 = 0) (hr : ∀ a, Radial a.degree (fun s => h s a))
    (hT : ∀ s, Approaches (finiteWeights e (h s) (h₀ s)) cubes.box (T s))
    (f : regular hk) (d : ι →₀ ℕ) (t : ℝ) :
    HasSum (fun x => ∑ c ∈ antidiagonal d,
      (covariance (T t) f (shiftMap hk hh x (velocity (fun s => h s c.1) t)) c.2).val)
      (velocity (fun s => T s d f) t).val :=
  velocity_of_entry he hh (.inl rfl) h₀ hr hT f d t (fun b => velocity (fun s => h s b) t)
    (weights_velocity e h₀ hr t)

theorem velocity_missing (he : Screen e) (hh : Homogeneous q)
    (h₀ : ∀ s, h s 0 = 0) (hr : ∀ a, Radial a.degree (fun s => h s a))
    {i : Site} (hT : ∀ s, Approaches (finiteWeights e (h s) (h₀ s)) (puncture i) (T s))
    (f : regular hk) (d : ι →₀ ℕ) (t : ℝ) :
    HasSum (fun x => ∑ c ∈ antidiagonal d,
      (covariance (T t) f (shiftMap hk hh x (velocity (fun s => h s c.1) t)) c.2).val)
      (velocity (fun s => T s d f) t).val :=
  velocity_of_entry he hh (.inr ⟨i,rfl⟩) h₀ hr hT f d t (fun b => velocity (fun s => h s b) t)
    (weights_velocity e h₀ hr t)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Reading.Orbit.Insertion.Variation
