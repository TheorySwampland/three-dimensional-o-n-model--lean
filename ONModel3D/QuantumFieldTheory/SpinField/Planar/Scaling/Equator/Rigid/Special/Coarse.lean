module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Shift
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Change.Net

/-! Uniform work on the actual spatially averaged tensor. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special

open Critical NonGaussian Filter Stress.Fixed Stress.Fixed.Construction
open QFTInfra.Foundation
open Trace.Source.Local.Report
open Selection Selection.Observation.Estimate
open Ward
open Ward.Radial (eventually_prices separation)
open Ward.Stream (active reading)
open Discrete.Common
open Discrete.Common.Stokes (predictionRadius)
open Discrete.Cover (horizon)
open Discrete.Cover.Increment (strain_cost eventually_grid)
open Peak.Wall (terminal)
open Response (mesh)
open Speed (spacing error)
open Mesh
open Mesh.Root (Nets)

variable {ν : Grid.Law} {α κ A D β P ξ σ d : ℝ} {k m : ℕ}

theorem smooth_estimated (hν : IsFreeBoundaryState betaChi ν)
    (W : Mesh.Grid.Window) (H : Mesh.Grid.Marks) (hk : 4 ≤ (k:ℝ))
    (hp : Mesh.Parameters α κ) (hd : 0 ≤ d) (hξ : 0 < ξ) (hξ₁ : ξ < 1)
    (hσ : 0 < σ) (hδ : ξ < 1/200 * (α/20) * κ)
    (ht : TensorWindow (fun t => Discrete.Change.reading
      (Mesh.Grid.Net.reading W ν H k) (reportScale α κ) d (terminal t)) ξ)
    (hm : 0 < m) (p : ℝ) :
    ∀ᶠ t in atTop,
      let n := terminal t
      let u := error ξ t ^ σ
      let r := Contact.width ξ (2*σ) t
      let M := horizon (spacing t) u
      let z := varianceUnit ν (Threshold.twoPoint_nonneg hν)
      let U := Mesh.sample (Mesh.Grid.Net.reading W ν H k) (reportScale α κ) d n
      let V := Discrete.Change.reading (Mesh.Grid.Net.reading W ν H k) (reportScale α κ) d n
      ∀ {x : Fin m → Site} {v : Fin m → Point 2} {A : Stokes.Potential} {w : ℝ},
        0 ≤ w → Probe n r M w u x v A → ∀ l : Fin m → Fin 2,
          (z (mesh n)).val^m * |reading ν (mesh n) V l x M A -
            reading ν (mesh n) U l x M A| ≤ error ξ t ^ p := by
  obtain ⟨A₀,hA,hc⟩ := Gap.Compact.productControl hν Current.bounded_twist
  obtain ⟨B,hB,hb⟩ := eventually_prices hν hξ hξ₁ hσ
  obtain ⟨D,hD,hf⟩ := Stokes.contract_data hν W H hk hp hd hξ hξ₁ hσ hδ ht
  have hcost := Stream.cost_pos m
  have hC : 0 < (m:ℝ)*3*A₀*D*Stream.cost m*(A₀*B)^m := by positivity
  filter_upwards [hb,strain_cost hν hp hξ hξ₁ hσ hδ m hC p,
    eventually_grid hp hξ hξ₁ hσ hδ,Stokes.scale hp hd,hf] with t hs hv hg he hh
  intro n u r M z U V x v A w hw e l
  let h := reportScale α κ n
  have hpu : 0 < u := Real.rpow_pos_of_pos (Selection.Speed.error_pos ξ t) _
  have hsep := separation (r := Contact.width ξ (2*σ) t) (L := predictionRadius ξ σ t)
    (by unfold predictionRadius; omega) e.apart
  have hy (y) (hy : y ∈ active M r x) := (Stokes.active_distance
    (ξ := ξ) (σ := σ) (t := t) e.apart hy).2
  have hg' := (Nat.le_succ _).trans hg.2.1
  have hU := Discrete.Change.sample_local (g := reportScale α κ) (n := n) (A := d)
    hν W H hk he.length he.depth (C := 102) le_rfl
  have hq : Discrete.Change.radius (reportScale α κ) n ≤ ⌈8*((n:ℝ)*h)⌉₊+1 := by
    have he' : h^8 ≤ h :=
      pow_le_of_le_one he.spacing.le (reportScale_le_one ..) (by decide : 8 ≠ 0)
    refine (Nat.floor_le_ceil _).trans ((Nat.ceil_mono ?_).trans (Nat.le_succ _))
    exact (mul_le_mul_of_nonneg_left he' (Nat.cast_nonneg _)).trans
      (le_mul_of_one_le_left (mul_nonneg (Nat.cast_nonneg _) he.spacing.le) (by norm_num))
  exact (smooth_error hν hU hs hA hc hw e hsep hy hg' hq
    (z (mesh n)).property hD hpu
    (hh A (Stream.cost m*u^(-13:ℝ)) (by positivity) e.bound) l).trans hv

theorem coarse (hν : IsFreeBoundaryState betaChi ν)
    (W : Grid.Window) (hk : 4 ≤ (k:ℝ))
    (hc : ∃ b : ℝ, ∀ R ≥ b, ∀ N ≥ b, Rotation.Control ν R N)
    (hr : Nets.Planes ν α) (hp : Parameters α κ) (hA : 1 < A) (hsize : κ*A*3 < 1)
    (hβ : 0 < β) (hP : 0 < P) (hu : Discrete.Change.Rigid.More.Uniform m ν W k D β P)
    (hξ : 0 < ξ) (hξ₁ : ξ < 1) (hσ : 0 < σ) (hδ : ξ < 1/200 * (α/20) * κ)
    (ht : TensorWindow (fun t => Discrete.Change.reading
      (Grid.Net.reading W ν (Grid.heights k D) k) (reportScale α κ) A (terminal t)) ξ)
    (hm : 0 < m) :
    ∀ᶠ t in atTop,
      let n := terminal t
      let h := reportScale α κ n
      let u := error ξ t ^ σ
      let r := Contact.width ξ (2*σ) t
      let M := horizon (spacing t) u
      let z := varianceUnit ν (Threshold.twoPoint_nonneg hν)
      let U := Discrete.Change.reading (Grid.Net.reading W ν (Grid.heights k D) k) (reportScale α κ) A n
      ∀ {x : Fin m → Site} {v : Fin m → Point 2} {B : Stokes.Potential},
        Probe n r M (h * depth A h) u x v B → ∀ l : Fin m → Fin 2,
          |(z (mesh n)).val^m * (Stream.reading ν (mesh n) U l x M B -
            work ν (mesh n) l x v)| ≤ 2 * error ξ t := by
  have hd := (zero_lt_one.trans hA).le
  filter_upwards [pointwise hν W hk hc hr hp hA hsize hβ hP hu hξ hξ₁ hσ hδ ht hm,
    smooth_estimated hν W (Grid.heights k D) hk hp hd hξ hξ₁ hσ hδ ht hm 1,
    Stokes.scale hp hd] with t ha hb hs
  intro n h u r M z U x v B e l
  have hw := mul_nonneg hs.spacing.le (zero_le_one.trans hs.depth)
  have hc := ha e l
  have hf := hb hw e l
  rw [abs_mul,abs_of_nonneg (pow_nonneg (z (mesh n)).property.le m)] at hc ⊢
  rw [Real.rpow_one] at hf hc
  rw [two_mul]
  exact (mul_le_mul_of_nonneg_left (abs_sub_le _ _ _) (pow_nonneg (z (mesh n)).property.le m)).trans
    ((mul_add ..).le.trans (add_le_add hf hc))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special
