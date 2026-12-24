module

public import ONModel3D.StatisticalMechanics.Stiffness.Slab.Gain
public import ONModel3D.StatisticalMechanics.Stiffness.Twist.Field
import Mathlib.Data.ZMod.ValMinAbs

/-! The normalized pressure increase of a periodic prism is at most the second
moment in time of its transverse kernel in a homogeneous field, up to the
contribution of the cutting planes and the fourth order of the rotation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Slab

open MeasureTheory PhaseDiagram LeeYang
open FixedCenter.Large (prismMap torusGain prismGain uniform action)
open QuantumFieldTheory.SpinField.Critical.Activation

variable {T : Type} [AddCommGroup T] [Fintype T] {N : ℕ+} {i j : Fin N} {β h : ℝ}


/-- The transverse kernel of a finite quotient in a homogeneous field. -/
def torusKernel (i j : Fin N) (β h : ℝ) (p : Site →+ T) (z : T) : ℝ :=
  kernel i j Prod.fst (FixedCenter.Large.target p) (fun _ => β) (fun _ => h) 0 z

theorem kernel_eq_fieldLaw (p : Site →+ T) (x y : T) :
    kernel (N := N) i j Prod.fst (FixedCenter.Large.target p) (fun _ => β) (fun _ => h) x y =
      ∫ η, (η x).val j * (η y).val j ∂(fieldLaw β p i h).toMeasure := by
  rw [← Twist.mean_field, kernel]
  refine congrArg (mean · _) (funext fun σ => ?_)
  rw [show action (N := N) β p = LayerBridge.Capacity.exchange Prod.fst
    (FixedCenter.Large.target p) (fun _ => β) from FixedCenter.Large.Plane.action_eq β p]
  simp only [act, projection, total, Finset.mul_sum]

/-- The kernel depends on the difference of the two sites. -/
theorem kernel_shift (p : Site →+ T) (x y : T) :
    kernel (N := N) i j Prod.fst (FixedCenter.Large.target p) (fun _ => β) (fun _ => h) x y =
      torusKernel i j β h p (y - x) := by
  rw [torusKernel, kernel_eq_fieldLaw, kernel_eq_fieldLaw]
  have hs := stationary_fieldLaw (N := N) β p i h x
  have hc : Continuous fun η : PeriodicConfig N T => (η 0).val j * (η (y - x)).val j :=
    (ExternalField.Decay.continuous_coord (0:T) j).mul (ExternalField.Decay.continuous_coord (y-x) j)
  have h1 := integral_map (μ := (fieldLaw β p i h).toMeasure) hs.measurable.aemeasurable
    hc.aestronglyMeasurable
  rw [hs.map_eq] at h1
  rw [h1]
  refine integral_congr_ae (ae_of_all _ fun η => ?_)
  simp only [torusShift, add_zero, add_sub_cancel]

variable {k n M : ℕ} [NeZero M]

/-- The second moment of the kernel in the time direction. -/
def timeMoment (i j : Fin N) (β h : ℝ) (L M : ℕ) [NeZero L] [NeZero M] : ℝ :=
  ∑ z : ZMod L × Plate M, (z.1.valMinAbs : ℝ)^2 * torusKernel i j β h (prismMap L M) z

variable [NeZero (k*(n+1))]

theorem slab_moment_le (h2 : 2 ≤ N.val) (h4 : N.val ≤ 4) (hij : i ≠ j) (hβ : 0 ≤ β) (hh : 0 ≤ h)
    (hn : 1 ≤ n) (hk : 2 ≤ k) :
    ∑ x : Layers n M, ∑ y : Layers n M, ((height x : ℝ) - height y)^2 *
        kernel (N := N) i j Prod.fst head (bond β) (endField height n β h) x y ≤
      (n * (M:ℝ)^2) * timeMoment (N := N) i j β h (k*(n+1)) M := by
  let s : Fin k := ⟨0, by omega⟩
  let e (x : Layers n M) := cells k n M (.inl (s,x))
  have he (x y : Layers n M) : (e y - e x).1 = (((height y : ℤ) - height x : ℤ) : ZMod (k*(n+1))) := by
    simp only [e, cells_free, Prod.fst_sub, level, height, Fin.val_succ, s]
    push_cast
    ring
  have hv (x y : Layers n M) : ((e y - e x).1.valMinAbs : ℤ) = (height y : ℤ) - height x := by
    refine (ZMod.valMinAbs_spec _ _).mpr ⟨he x y, ?_⟩
    have h1 := x.1.isLt
    have h3 := y.1.isLt
    have h5 : 2 * (n+1) ≤ k * (n+1) := Nat.mul_le_mul_right _ hk
    simp only [height, Set.mem_Ioc]
    omega
  have hK (z : ZMod (k*(n+1)) × Plate M) :
      0 ≤ torusKernel (N := N) i j β h (prismMap (k*(n+1)) M) z :=
    kernel_nonneg hij (fun _ => hβ) _ _
  have h1 (x : Layers n M) : ∑ y : Layers n M, ((height x : ℝ) - height y)^2 *
      kernel (N := N) i j Prod.fst head (bond β) (endField height n β h) x y ≤
        timeMoment (N := N) i j β h (k*(n+1)) M := by
    have h3 (y : Layers n M) : ((height x : ℝ) - height y)^2 *
        kernel (N := N) i j Prod.fst head (bond β) (endField height n β h) x y ≤
          ((e y - e x).1.valMinAbs : ℝ)^2 *
            torusKernel (N := N) i j β h (prismMap (k*(n+1)) M) (e y - e x) := by
      have h5 : ((e y - e x).1.valMinAbs : ℝ) = (height y : ℝ) - height x := by
        rw [hv]
        push_cast
        rfl
      rw [h5, ← kernel_shift, ← pinned_kernel (k := k) hn hij s x y,
        show ((height x : ℝ) - height y)^2 = ((height y : ℝ) - height x)^2 by ring]
      exact mul_le_mul_of_nonneg_left (pinned_le_kernel h2 h4 hij (fun _ => hβ) (fun _ => hh)
        (cells k n M) _ _) (sq_nonneg _)
    refine (Finset.sum_le_sum fun y _ => h3 y).trans ?_
    have hinj : Function.Injective fun y => e y - e x := by
      intro y y' hy
      have h5 : e y = e y' := sub_left_injective hy
      exact congrArg Prod.snd (Sum.inl_injective ((cells k n M).injective h5))
    refine le_of_eq_of_le (Finset.sum_map Finset.univ ⟨_, hinj⟩
      fun z : ZMod (k*(n+1)) × Plate M => (z.1.valMinAbs : ℝ)^2 *
        torusKernel (N := N) i j β h (prismMap (k*(n+1)) M) z).symm ?_
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      fun z _ _ => mul_nonneg (sq_nonneg _) (hK z)
  refine (Finset.sum_le_sum fun x _ => h1 x).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_prod,
    ZMod.card, nsmul_eq_mul]
  push_cast
  ring

/-- The bound of the normalized pressure increase at a finite distance of the planes. -/
theorem prismGain_le (h3 : 3 ≤ N.val) (h4 : N.val ≤ 4) (hij : i ≠ j) (hβ : 0 < β) (hh : 0 < h)
    (hh1 : h ≤ 1) (hn : 1 ≤ n) (hk : 2 ≤ k) {t : ℝ} (ht : 0 < t) (ht1 : t * ((n:ℝ) + 1) < 1/2) :
    prismGain (N := N) β i j (k*(n+1)) M t ≤ h^2 / 2 * timeMoment (N := N) i j β h (k*(n+1)) M +
      4 * momentBound β / (h * ((n:ℝ) + 1)) + 128 * β * t^2 * ((n:ℝ) + 1)^2 := by
  have h2 : 2 ≤ N.val := by omega
  have hM : (0:ℝ) < M := Nat.cast_pos.mpr (NeZero.pos M)
  have hk0 : (0:ℝ) < k := Nat.cast_pos.mpr (by omega)
  let m : ℝ := (n:ℝ) + 1
  have hm : 0 < m := by positivity
  let S := timeMoment (N := N) i j β h (k*(n+1)) M
  have hS : 0 ≤ S := Finset.sum_nonneg fun z _ => mul_nonneg (sq_nonneg _)
    (kernel_nonneg hij (fun _ => hβ.le) _ _)
  let Q := ∑ x : Layers n M, ∑ y : Layers n M, ((height x : ℝ) - height y)^2 *
    kernel (N := N) i j Prod.fst head (bond β) (endField height n β h) x y
  let B := t^2 / 2 * (h^2 / 2 * Q + 2 * (momentBound β * (M:ℝ)^2 / h)) +
    64 * (β * (M:ℝ)^2) * t^4 * m^3
  have hB := end_value_le (N := N) h2 h4 hij (layered (n := n) (M := M) hβ.le) hβ
    (pow_pos hM 2) hn hh hh1 (t := t) (by rwa [abs_of_pos ht])
  have hg := torusGain_le (N := N) (k := k) (M := M) (B := B) h3 h4 hij hβ.le hh.le hn hB
  have hQ : Q ≤ (n * (M:ℝ)^2) * S := slab_moment_le h2 h4 hij hβ.le hh.le hn hk
  have hQ' : Q ≤ (m * (M:ℝ)^2) * S := hQ.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (sq_nonneg _)) hS)
  have hL : ((k*(n+1) : ℕ) : ℝ) = k * m := by
    push_cast
    rfl
  rw [prismGain, hL, div_le_iff₀ (by positivity)]
  refine (mul_le_mul_of_nonneg_left hg zero_le_two).trans ?_
  have h5 : t^2 / 2 * (h^2 / 2 * Q) ≤ t^2 / 2 * (h^2 / 2 * ((m * (M:ℝ)^2) * S)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hQ' (by positivity)) (by positivity)
  have h6 : (h^2 / 2 * S + 4 * momentBound β / (h * m) + 128 * β * t^2 * m^2) *
      (t^2 * (k * m * (M:ℝ)^2)) = 2 * (k * (t^2 / 2 * (h^2 / 2 * ((m * (M:ℝ)^2) * S)) +
        t^2 / 2 * (4 * (momentBound β * (M:ℝ)^2 / h)) + 64 * (β * (M:ℝ)^2) * t^4 * m^3)) := by
    field_simp
    ring
  change _ ≤ (h^2 / 2 * S + 4 * momentBound β / (h * m) + 128 * β * t^2 * m^2) *
    (t^2 * (k * m * (M:ℝ)^2))
  rw [h6]
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ hk0.le) zero_le_two
  have h7 : 0 ≤ momentBound β * (M:ℝ)^2 / h := by
    unfold momentBound
    positivity
  have h8 : 0 ≤ t^2 / 2 * (2 * (momentBound β * (M:ℝ)^2 / h)) := by positivity
  simp only [B, mul_add]
  linarith only [h5, h8]

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Slab
end
