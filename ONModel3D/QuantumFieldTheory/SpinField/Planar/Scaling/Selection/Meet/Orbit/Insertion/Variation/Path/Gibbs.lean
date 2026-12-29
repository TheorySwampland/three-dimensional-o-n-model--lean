module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Orbit.Insertion.Variation.Path.Assembly
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Orbit.Insertion.Variation.Path.Normalized
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Center.Update.Radial

/-! Finite covariance identities pass to the actual posterior by
polynomial interpolation at each fixed order. Both kinds of output
window use the same interpolation argument. -/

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

theorem weights_radial (e : Estimates hk) (h₀ : ∀ s, h s 0 = 0)
    (hr : ∀ a, Radial a.degree (fun s => h s a)) (n : ℕ) (d : ι →₀ ℕ) :
    Radial d.degree (fun s => (finiteWeights e (h s) (h₀ s) n).entry d) :=
  boltzmann_radial e (fun s a => potential hk n (h s a))
    (fun s => by rw [h₀,potential_zero]) (fun a => (hr a).map (potentialMap hk n)) d

theorem posterior_radial (h₀ : ∀ s, h s 0 = 0) (hr : ∀ a, Radial a.degree (fun s => h s a))
    (hT : ∀ s, Approaches (finiteWeights e (h s) (h₀ s)) J (T s)) (f : regular hk)
    (d : ι →₀ ℕ) : Radial d.degree (fun s => T s d f) := by
  let w := fun n s => finiteWeights e (h s) (h₀ s) n
  exact radial_limit (w := w) hT f d (fun n =>
    radial_read (w := w n) (weights_radial e h₀ hr n) (J n) f d)

theorem velocity_of_entry (he : Screen e) (hh : Homogeneous q)
    (hJ : J = cubes.box ∨ ∃ i, J = puncture i)
    (h₀ : ∀ s, h s 0 = 0) (hr : ∀ a, Radial a.degree (fun s => h s a))
    (hT : ∀ s, Approaches (finiteWeights e (h s) (h₀ s)) J (T s)) (f : regular hk)
    (d : ι →₀ ℕ) (t : ℝ) (v : Row ι hk)
    (hv : ∀ n a, velocity (fun s => (finiteWeights e (h s) (h₀ s) n).entry a) t =
      convolve (fun b => potential hk n (v b)) (finiteWeights e (h t) (h₀ t) n).entry a) :
    HasSum (fun x => ∑ c ∈ antidiagonal d,
      (covariance (T t) f (shiftMap hk hh x (v c.1)) c.2).val)
      (velocity (fun s => T s d f) t).val := by
  let w := fun n s => finiteWeights e (h s) (h₀ s) n
  have ht := velocity_limit (w := w) hT f d t (fun n =>
    radial_read (w := w n) (weights_radial e h₀ hr n) (J n) f d)
  refine combine_path he hh hJ (hT t) f v d _ (ht.congr' ?_)
  exact .of_forall fun n => congrArg Subtype.val
    (normalized_velocity (w := w n) (weights_radial e h₀ hr n) t
      (fun b => potential hk n (v b)) (hv n) (J n) f d)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Reading.Orbit.Insertion.Variation
