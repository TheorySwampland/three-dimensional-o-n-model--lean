module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Insertion.Path
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Insertion.Point.Remove
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The first source hole around the magnetic point is made without
a free wall. Its cost is the product of the sensor and source scales
in the full tilted law. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Insertion.Frame

open NonGaussian Filter MeasureTheory Real Set StatisticalMechanics Stress.Fixed
open QFTInfra.Foundation (Point)
open QFTInfra.LatticeMaximalCorrelation (shift)
open Rigid.Special.Source.Insertion (point_bounded)

variable {F : Frame} {B C L M d r : ℝ} {N N' : ℕ} {z : Site} {f : Point 2 → ℝ} {H : Observable}

theorem point_at (F : Frame) (z : Site) : shift z (F.point 0) = F.point (F.position z) := by
  rw [← point_shift,zero_add]

theorem point_remove (hν : IsFreeBoundaryState betaChi F.ν) (hρ : 0 < F.ρ)
    (hl : 1 ≤ F.ρ * exp F.t) (hr : F.ρ ≤ r) (hv : 8*r ≤ 1)
    (hc : LocalCost F.ν B C N) (hN : N ≤ ⌈8*r*exp F.t⌉₊)
    (hs : SensorCost F.ν B L N') (hN' : N' ≤ ⌈2*F.ρ*exp F.t⌉₊)
    (hf : PositiveSource f B) (ho : F.Clear d z H M) :
    |F.mean f (F.point (F.position z) * H) - F.through z f (F.point 0) H r| ≤
      M/F.ρ^3 * expense (2*F.ρ) * expense (8*r) * (L+C) := by
  let X := F.point (F.position z)
  let g := F.removed r z f
  let Y := X * H * F.decrement g
  have hg := hf.removed F r z
  have hx : IsBoundedObservable (X*H) := (point_bounded hρ _).mul ho.bounded
  have hy : IsBoundedObservable Y := hx.mul (decrement_bounded hρ hg.toCompactSource)
  have he := F.covers_point hl z
  have hk := covers_removed hρ hl hr z f
  obtain ⟨S,hS,_⟩ := ho.region
  let P := move z (box ⌈2*F.ρ*exp F.t⌉₊)
  let Q := move z (box ⌈8*r*exp F.t⌉₊)
  have hd : DependsOn Y (↑((P ∪ S) ∪ Q) : Set Site) := by
    intro σ τ e
    have hh : DependsOn (X*H) (↑(P ∪ S) : Set Site) := fun _ _ e' => congrArg₂ (· * ·)
      (((point_support hρ he).mono (Finset.coe_subset.mpr Finset.subset_union_left)) e')
      ((hS.mono (Finset.coe_subset.mpr Finset.subset_union_right)) e')
    exact congrArg₂ (· * ·)
      ((hh.mono (Finset.coe_subset.mpr Finset.subset_union_left)) e)
      (((hk.decrement_support hρ hg.toCompactSource).mono
        (Finset.coe_subset.mpr Finset.subset_union_right)) e)
  rw [through,point_at,abs_sub_comm,blank,read_remove hρ hf.toCompactSource hg.toCompactSource hx]
  refine mean_abs_limit hν hρ hf hy hd ?_
  filter_upwards [eventually_subset_box P,eventually_subset_box Q] with n hP hQ
  have hv' : 2*F.ρ ≤ 1 := by linarith only [hr,hv,hρ]
  have ht := hs.window rfl hρ hv' hl hN' hf (z := z)
    (D := box n) (fun w hw => hP (he w hw))
  have hs' : 1 ≤ 8*r*exp F.t := by
    linarith only [hl,mul_le_mul_of_nonneg_right hr (exp_pos F.t).le]
  have hu := hc.window rfl hρ ⟨by linarith only [hρ,hr],hv⟩ hs' hN hf hg hk (hk.mono hQ)
  refine ht.remove hu hy (div_nonneg ho.nonneg (pow_nonneg hρ.le _)) fun σ => ?_
  change |X σ * H σ * (exp (-F.field g σ)-1)| ≤
    M/F.ρ^3 * |F.ρ^3 * X σ| * |exp (-F.field g σ)-1|
  rw [abs_mul,abs_mul,abs_mul,abs_of_pos (pow_pos hρ 3)]
  refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
  exact (mul_le_mul_of_nonneg_left (ho.price σ) (abs_nonneg _)).trans_eq (by field_simp)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Insertion.Frame
