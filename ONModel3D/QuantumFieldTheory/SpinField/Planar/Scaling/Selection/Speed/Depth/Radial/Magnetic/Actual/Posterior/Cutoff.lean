module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Posterior.Border

/-! The finite posterior uses a different layer cutoff from the
standard one. Compare both cutoffs with their minimum and then
cancel the removed shell at exactly the chosen cutoff. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Posterior

open Finset Filter MeasureTheory Reference Reference.Action Reference.Action.Series
open Meet.Reading Meet.Reading.Orbit
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open LocalTest (regular times finite_step)
open Cylinder (inject)
open Actual.Reverse (Test lift)
open Recovery.Layer.Band.Tree (combine le_combine extract)
open Chain.Scale.Report.Gain.Carrier
open scoped Classical Topology

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {q : Letters A} {m s k n : ℕ} {K : Channel (width m) A} {hk : K.push q = q}

open Insertion
open Meet.Restart.Layer (potential)

theorem range_close (hk : K.push q = q) (hh : Homogeneous q) (x : regular hk) :
    Close (fun n => potential hk (n+1) x)
      (fun n => sumAt hk (wholeBox m n) (radius m n) x) := by
  let r := fun n => min (n+1) (radius m n)
  have hr : ∀ᶠ n in atTop, n ≤ 16 * (r n+1) := by
    filter_upwards with n
    have hn := le_combine n m
    unfold r radius
    omega
  have hV : ∀ᶠ n in atTop, wholeBox m n ⊆ box (combine (n+1) m) :=
    .of_forall fun _ => le_rfl
  exact (sumAt_close hk hh x hV (s := fun n => n+1)
    (.of_forall fun _ => min_le_left ..) hr).trans
    (sumAt_close hk hh x hV (s := radius m) (.of_forall fun _ => min_le_right ..) hr).symm

def trimTable (hk : K.push q = q) (h : Insertion.Row Unit hk) : Insertion.Potential Unit hk :=
  fun n d => trimmed hk n (h d)

variable {h : Insertion.Row Unit hk}

theorem table_zero (h₀ : h 0 = 0) (n : ℕ) : trimTable hk h n 0 = 0 := by
  rw [trimTable,trimmed,h₀,sumAt_zero]

theorem shell_close (hh : Homogeneous q) (h₀ : h 0 = 0) (d : Unit →₀ ℕ) :
    Close (fun n => (shell hk hh h h₀).full h n d) (fun n => trimTable hk h n d) := by
  let extra := fun n => (shell hk hh h h₀).extra n d
  have he : extra + (fun n => sumAt hk (wholeBox m n) (radius m n) (h d)) =
      (fun n => trimTable hk h n d) := by
    funext n
    rw [Pi.add_apply,sumAt_add hk (inner_subset m n)]
    exact neg_add_cancel_left _ _
  rw [← he]
  exact (Close.refl extra).add (range_close hk hh (h d))

theorem table_close (hh : Homogeneous q) (e : Estimates hk) (h₀ : h 0 = 0)
    (f : regular hk) (d : Unit →₀ ℕ) :
    let s := shell hk hh h h₀
    Close (response (Insertion.exponential e (s.full h) (s.full_zero h₀)) s.window (fun _ => f) d)
      (response (Insertion.exponential e (trimTable hk h) (table_zero h₀)) s.window (fun _ => f) d) := by
  intro s
  have hm := s.full_bound hh h
  exact close_response s.window (moderate_entry e (s.full_zero h₀) hm) (Moderate.const f)
    (close_entry e (s.full_zero h₀) (table_zero h₀) hm (shell_close hh h₀)) (Close.refl _) d

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Posterior
end
