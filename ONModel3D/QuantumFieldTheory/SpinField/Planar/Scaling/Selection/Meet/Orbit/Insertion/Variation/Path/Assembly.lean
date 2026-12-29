module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Orbit.Insertion.Variation.Path.Limit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Orbit.Insertion.Variation.Missing

/-! Pass a finite sum over formal orders through the true spatial
sum. Each summand carries the all-moment, rapidly summable error from
the moving-site comparison. -/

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

omit [DecidableEq ι] in
theorem gather {I : Type*} (s : Finset I) (u : I → ℕ → regular hk)
    (g : I → Site → regular hk) (z : regular hk)
    (h : ∀ i, ∃ y : regular hk, HasSum (fun x => (g i x).val) y.val ∧
      Close (u i) (fun _ => y))
    (ht : Tendsto (fun n => (∑ i ∈ s, u i n).val) atTop (𝓝 z.val)) :
    HasSum (fun x => ∑ i ∈ s, (g i x).val) z.val := by
  choose y hy hc using h
  have hu (i : I) : Tendsto (fun n => (u i n).val) atTop (𝓝 (y i).val) := by
    simpa only [sub_add_cancel,zero_add] using
      (hc i).tends.add (tendsto_const_nhds (x := (y i).val))
  simp only [Submodule.coe_sum] at ht
  rw [tendsto_nhds_unique ht (tendsto_finsetSum s fun i _ => hu i)]
  exact hasSum_sum fun i _ => hy i

variable {h : Row ι hk} {J : ℕ → Finset Site} {T : (ι →₀ ℕ) → Module.End ℝ (regular hk)}

theorem combine_path (he : Screen e) (hh : Homogeneous q)
    (hJ : J = cubes.box ∨ ∃ i, J = puncture i) {h₀ : h 0 = 0}
    (hT : Approaches (finiteWeights e h h₀) J T)
    (f : regular hk) (v : Row ι hk) (d : ι →₀ ℕ) (z : regular hk)
    (ht : Tendsto (fun n => (∑ c ∈ antidiagonal d, covariance
      (evaluation (finiteWeights e h h₀ n) (J n)) f (potential hk n (v c.1)) c.2).val)
        atTop (𝓝 z.val)) :
    HasSum (fun x => ∑ c ∈ antidiagonal d, (covariance T f (shiftMap hk hh x (v c.1)) c.2).val)
      z.val := by
  refine gather (antidiagonal d)
    (fun c n => covariance (evaluation (finiteWeights e h h₀ n) (J n))
      f (potential hk n (v c.1)) c.2)
    (fun c x => covariance T f (shiftMap hk hh x (v c.1)) c.2) z (fun c => ?_) ht
  rcases hJ with rfl | ⟨i,rfl⟩
  · exact (absolute he hh hT f (v c.1) c.2).2
  exact (absolute_missing he hh hT f (v c.1) c.2).2

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Reading.Orbit.Insertion.Variation
