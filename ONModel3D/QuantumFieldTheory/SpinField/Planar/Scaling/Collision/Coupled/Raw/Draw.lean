module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Coupled.Pair
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Cloud.Sample

/-! The two endpoint windows sample independently. A uniform bound
on the words in their supports survives both averages. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Coupled

open Collision.Evolution (draw draw_error)
open Replica.Free (Dose Legs)

theorem draw_one_bound {x : Dose} (hx : Cloud.Prob x) {F : Legs → ℝ} {i j : ℕ} {M : ℝ}
    (he : ∀ u : Legs, u.length = i+j → (∀ l ∈ u, l.2 ∈ x.support) → |F u| ≤ M) :
    |draw x i j F| ≤ M := by
  have h := draw_error (i := i) (j := j) (f := F) (g := fun _ => 0) (k := fun _ => 0)
    (t := 0) (ε := M) hx (fun u hu hs => by simpa using he u hu hs)
  simpa only [draw, Cloud.sample_zero, zero_mul, add_zero, sub_zero] using h

theorem draw_bound {x y : Dose} (hx : Cloud.Prob x) (hy : Cloud.Prob y)
    {F : Legs → Legs → ℝ} {i j l m : ℕ} {M : ℝ}
    (he : ∀ u w : Legs, u.length = i+j → w.length = l+m →
      (∀ k ∈ u, k.2 ∈ x.support) → (∀ k ∈ w, k.2 ∈ y.support) → |F u w| ≤ M) :
    |draw x i j (fun u => draw y l m (F u))| ≤ M :=
  draw_one_bound hx fun u hu hx' => draw_one_bound hy fun w hw hy' => he u w hu hw hx' hy'

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Coupled
