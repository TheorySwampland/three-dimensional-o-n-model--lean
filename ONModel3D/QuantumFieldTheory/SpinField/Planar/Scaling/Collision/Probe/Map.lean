module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Probe.Definition
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Cloud.Linear.Basic

/-! A linear functional of the exterior readings commutes with every
finite average and with both endpoint combinations. All identities
here hold for signed coefficients. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Probe

open QFTInfra.Foundation
open Collision.Projection (Reading fold applyWord)
open Collision.Evolution (draw combine)
open Collision.Coupled (product)
open Replica.Free (Dose Legs)

variable (L : Reading →ₗ[ℝ] ℝ)

theorem map_scale (t : ℝ) (F : Reading) :
    L (fun P N => t * F P N) = t * L F :=
  L.map_smul t F

private theorem map_ratio (F : Reading) (t : ℝ) :
    L (fun P N => F P N / t) = L F / t := by
  simp only [div_eq_inv_mul, map_scale]

private theorem map_plus (F G : Reading) :
    L (fun P N => F P N + G P N) = L F + L G :=
  L.map_add F G

theorem map_finset {I : Type*} (s : Finset I) (F : I → Reading) :
    L (fun P N => ∑ i ∈ s, F i P N) = ∑ i ∈ s, L (F i) := by
  have he : (fun P N => ∑ i ∈ s, F i P N) = ∑ i ∈ s, F i := by
    funext P N
    simp only [Finset.sum_apply]
  rw [he, _root_.map_sum]

theorem map_sum {I : Type} (D : I →₀ ℝ) (F : I → Reading) :
    L (fun P N => Cloud.sum D (fun i => F i P N)) = Cloud.sum D (fun i => L (F i)) := by
  unfold Cloud.sum
  rw [map_finset L D.support (fun i P N => D i * F i P N)]
  exact Finset.sum_congr rfl fun i _ => map_scale L (D i) (F i)

theorem map_sample (D : List Dose) (F : List Site → Reading) :
    L (fun P N => Cloud.sample D (fun p => F p P N)) = Cloud.sample D (fun p => L (F p)) := by
  simpa only [Cloud.sum_draw] using map_sum L (Cloud.draw D) F

theorem map_fold (x : Dose) (n : ℕ) (F : Legs → Reading) :
    L (fun P N => fold x n (fun p => F p P N)) = fold x n (fun p => L (F p)) := by
  simp only [fold, map_sample, map_ratio, map_finset]

theorem map_draw (x : Dose) (i j : ℕ) (F : Legs → Reading) :
    L (fun P N => draw x i j (fun p => F p P N)) = draw x i j (fun p => L (F p)) := by
  simp only [draw, map_sample]

theorem map_applyWord (x y u : Dose) (k : ℕ) (F : Legs → Legs → Legs → Reading) :
    L (fun P N => applyWord x y u k (fun i j l => F i j l P N)) =
      applyWord x y u k (fun i j l => L (F i j l)) := by
  simp only [applyWord, map_fold]

theorem map_combine (e : Bool) (k : ℕ) (v : ℝ × ℝ) (F : ℕ → ℕ → Reading) :
    L (fun P N => combine e k v (fun i j => F i j P N)) =
      combine e k v (fun i j => L (F i j)) := by
  simp only [combine, map_plus, map_scale]

theorem map_product (k : ℕ) (v w : ℝ × ℝ) (F : ℕ → ℕ → ℕ → ℕ → Reading) :
    L (fun P N => product k v w (fun i j l m => F i j l m P N)) =
      product k v w (fun i j l m => L (F i j l m)) := by
  simp only [product, map_combine]

theorem map_avg (n : ℕ) (x : Point 2) (r : ℝ) (F : Site → Reading) :
    L (fun P N => Ring.avg n x r (fun i => F i P N)) = Ring.avg n x r (fun i => L (F i)) := by
  simp only [Ring.avg, map_ratio, map_finset]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Probe
