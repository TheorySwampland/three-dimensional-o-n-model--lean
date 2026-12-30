module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Condition.Shell.Iterate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Condition.Shell.Wall
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shell.Arm.Aligned

/-! Two transverse spins, one inside a stack of positive shells and
one outside, can each be replaced by its prediction from a small wall.
The attenuation then multiplies both local magnetizations. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Condition

open NonGaussian MeasureTheory
open StatisticalMechanics StatisticalMechanics.PhaseDiagram StatisticalMechanics.LayerBridge
open Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.WallGate
open Stress.Fixed.Gap Stress.Fixed.Gap.Pressure
open Critical.Cut (box_subset)
open Profile (sine wall wall_depends wall_supported neighborhood_wall wall_le)
open Scaling.Thermal.Dose (arm)
open Sphere.Barrier.Shell (Stock Load beyond loss loss_nonneg grow)
open Sphere.Barrier (Spin.probe Spin.pair Shell.weight Shell.ferro)
open Current.Twist (transverse transverse_nonneg)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {K k δ : ℝ}
    {Ω : Finset Site} {s u R n : ℕ} {t : Site → ℝ}

theorem wall_beyond {x : Site} (h : neighborhood (move x (box u)) ⊆ Ω \ box R) :
    Supported (beyond Ω R) (sample Ω (wall u x)) := by
  intro z w hzw
  refine wall_depends u x fun y hy => ?_
  unfold fillRegion
  split
  · next hm =>
      exact congrArg XY.point.symm (hzw ⟨y,hm⟩ (mem_region.mpr (h hy)))
  · rfl

private theorem point_pair (o i j : ↥Ω) (t : Site → ℝ) :
    transverse Ω (fun a => t a.val) i j =
      Twist.average (Shell.weight o Ω t) ((fun z => XY.im (z i)) * fun z => XY.im (z j)) := by
  have hq (x : ↥Ω) : Spin.probe (Pi.single x 1 : ↥Ω → ℝ) = fun z => XY.im (z x) := by
    funext z
    simp [Spin.probe,Pi.single_apply,ite_mul]
  have hp (x : ↥Ω) : LeeYang.projection (Pi.single x 1) (N := 2) 1 =
      fun σ => (σ x).val 1 := by
    funext σ
    simp [LeeYang.projection,Pi.single_apply,ite_mul]
  have h := Spin.pair o t (Pi.single i 1) (Pi.single j 1)
  rw [Sphere.Probe.Box.pair,hq,hq,hp,hp] at h
  exact h

private theorem two_walls (o i j : ↥Ω) (ht : Load R n δ t)
    (hi : i.val ∈ box s) (hs : 2*s+1 ≤ R) (hΩ : box R ⊆ Ω)
    (hj : neighborhood (move j.val (box u)) ⊆ Ω \ box (1024^n*R)) :
    transverse Ω (fun a => t a.val) i j = Twist.average (Shell.weight o Ω t)
      (sample Ω (wall s i.val) * sample Ω (wall u j.val)) := by
  have hJ := hj.trans Finset.sdiff_subset
  have hI : move i.val (box s) ⊆ box R := Shell.Arm.move_subset hi (by omega)
  have ho {x : Site} (hx : x ∈ neighborhood (move j.val (box u))) :
      x ∉ box (1024^n*R) := (Finset.mem_sdiff.mp (hj hx)).2
  have hx : i.val ∉ move j.val (box u) := fun h =>
    ho (subset_neighborhood _ h) (box_subset ((show s ≤ R by omega).trans (grow R n)) hi)
  have he := wall_average o j hJ (fun y hy => ht.2.2.2 y (ho (subset_neighborhood _ hy)))
    (G := observe (sine i.val)) (fun _ _ h =>
      congrArg (fun z : Spin 2 => z.val 1) (h i.val i.property))
    (fun _ _ h => congrArg (fun z : Spin 2 => z.val 1) (h i.val hx))
  have hq : sample Ω (observe (sine i.val)) = fun z => XY.im (z i) := funext (sample_sine i)
  rw [hq,mul_comm,mul_comm (fun z : ↥Ω → Circle => XY.im (z j))] at he
  rw [point_pair o i j t,← he]
  refine (wall_average o i ((neighborhood_wall hi hs).trans hΩ)
    (fun y hy => ht.2.2.1 y (hI hy)) ((wall_depends u j.val).mono (Finset.coe_subset.mpr hJ))
    ((wall_depends u j.val).mono ?_)).symm
  exact fun x hx hz => ho hx (box_subset (grow R n) (hI hz))

/-- Only the positive field in the annulus is used. -/
theorem rapid (i j : ↥Ω) (hR : 8 ≤ R) (hk : 1 < k) (hδ : 0 ≤ δ)
    (h : Stock ν K k δ Ω R n) {p : ↥Ω → ℝ} (hp : 0 ≤ p)
    (hb : ∀ a : ↥Ω, a.val ∈ box (1024^n*R) \ box R → δ ≤ p a)
    (hi : i.val ∈ box s) (hs : 2*s+1 ≤ R) (hΩ : box R ⊆ Ω)
    (hj : neighborhood (move j.val (box u)) ⊆ Ω \ box (1024^n*R)) :
    transverse Ω p i j ^ 2 ≤ loss k ^ n * arm betaChi (box s) 0 ^ 2 * arm betaChi (box u) 0 ^ 2 := by
  obtain ⟨t,H,b,_,ht,_,_,hb₀,_,_,_,_,he⟩ := iterate i hR hk hδ h (Finset.Subset.refl _)
    Finset.sdiff_subset (a := 0) le_rfl (fun _ _ => rfl)
    (continuous_sample (wall u j.val).continuous) (wall_odd (hj.trans Finset.sdiff_subset))
    (fun _ => wall_le u j.val _) (wall_beyond hj)
  have hl : (fun a : ↥Ω => t a.val) ≤ p := by
    intro a
    by_cases hx : a.val ∈ box (1024^n*R)
    · by_cases hy : a.val ∈ box R
      · simp only [ht.2.2.1 _ hy]
        exact hp a
      exact (ht.2.1 a.val).trans (hb a (Finset.mem_sdiff.mpr ⟨hx,hy⟩))
    simp only [ht.2.2.2 _ hx]
    exact hp a
  have hm : transverse Ω p i j ≤ transverse Ω (fun a => t a.val) i j :=
    Stiffness.Slab.kernel_anti (N := 2) (i := 0) (j := 1) (u := (Current.Twist.graph Ω).left)
      (v := (Current.Twist.graph Ω).right) (h := fun a : ↥Ω => t a.val)
      (by decide) (by decide) (by decide) (Current.Twist.graph Ω).nonneg (fun a => ht.1 a.val) hl i j
  refine (pow_le_pow_left₀ (transverse_nonneg p i j) hm 2).trans ?_
  specialize he _ (continuous_sample (wall s i.val).continuous) (wall_supported hi hs)
  rw [zero_add,zero_add] at he
  rw [two_walls i i j ht hi hs hΩ hj]
  exact he.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (square_le (Shell.ferro i H hb₀) (continuous_sample (wall s i.val).continuous)
      (fun _ => wall_le s i.val _)) (pow_nonneg (loss_nonneg hk) _)) (sq_nonneg _))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Condition
end
