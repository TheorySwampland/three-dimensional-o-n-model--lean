module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Insertion.Change
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Insertion.Point.Pressure
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Price.Mixed
import Mathlib.Tactic.Linarith

/-! The difference between the full tilt and its punctured numerator
is an observable in the original tilted law. Its entire source is
supported within the ball used in the local exponential estimate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Insertion

open NonGaussian Filter MeasureTheory Real Set StatisticalMechanics Stress.Fixed
open QFTInfra.Foundation (Point)

variable {F : Frame} {f g : Point 2 → ℝ} {B r : ℝ} {X : Observable} {D : Finset Site}

theorem PositiveSource.removed (hf : PositiveSource f B) (F : Frame) (u : ℝ) (z : Site) :
    PositiveSource (F.removed u z f) B := by
  refine ⟨hf.toCompactSource.removed F u z,fun x => ?_⟩
  have hh := hf.range x
  exact ⟨mul_nonneg hh.1 (cut_mem _ _).1,(mul_le_of_le_one_right hh.1 (cut_mem _ _).2).trans hh.2⟩

namespace Frame

def decrement (F : Frame) (g : Point 2 → ℝ) : Observable := fun σ => exp (-F.field g σ) - 1

theorem decrement_eq (F : Frame) (g : Point 2 → ℝ) : F.decrement g = F.weight (-g) - 1 := by
  funext σ
  simp only [decrement,weight,field,Pi.neg_apply,neg_mul,integral_neg,Pi.sub_apply,Pi.one_apply]

theorem decrement_bounded (hρ : 0 < F.ρ) (hg : CompactSource g) :
    IsBoundedObservable (F.decrement g) := by
  rw [decrement_eq]
  exact (covered_weight hρ (f := -g) ⟨hg.integrable.neg,hg.compact.neg⟩).sub
    (.of_continuous continuous_const)

theorem CoversField.decrement_support (h : F.CoversField g D) (hρ : 0 < F.ρ)
    (hg : CompactSource g) : DependsOn (F.decrement g) (D : Set Site) :=
  fun _ _ e => congrArg (fun a => exp (-a) - 1) (h.field_support hρ hg e)

theorem read_remove (hρ : 0 < F.ρ) (hf : CompactSource f) (hg : CompactSource g)
    (hx : IsBoundedObservable X) :
    F.read f (f-g) X - F.mean f X = F.mean f (X * F.decrement g) := by
  change F.read f (f-g) X - F.read f f X = F.read f f (X * F.decrement g)
  rw [read_change hρ (hf.sub hg) hf hx,sub_right_comm f g f,sub_self,zero_sub,decrement_eq]

theorem covers_removed (hρ : 0 < F.ρ) (hl : 1 ≤ F.ρ * exp F.t)
    (hr : F.ρ ≤ r) (z : Site) (f : Point 2 → ℝ) :
    F.CoversField (F.removed r z f) (move z (box ⌈8*r*exp F.t⌉₊)) := by
  intro x hx w hw
  have hm : exp (-F.t) ≤ F.ρ := by
    rw [exp_neg,inv_le_iff_one_le_mul₀ (exp_pos _)]
    exact hl
  have he : dist x (F.position z) ≤ 4*r := by
    rw [dist_eq_norm]
    refine le_of_not_gt fun hk => hx ?_
    rw [removed,cut_zero (hρ.trans_le hr) hk.le,mul_zero]
  rw [moved_iff]
  refine le_trans (mul_le_mul_of_nonneg_right ((dist_triangle _ x _).trans ?_)
    (exp_pos _).le) (Nat.le_ceil _)
  linarith only [he,hw,hm,hr,hρ]

theorem mean_abs_limit (hν : IsFreeBoundaryState betaChi F.ν) (hρ : 0 < F.ρ)
    (hf : PositiveSource f B) (hx : IsBoundedObservable X) (hd : DependsOn X (D : Set Site))
    {M : ℝ} (hm : ∀ᶠ n in atTop, Price.mean (box n) (F.site f) (fun σ => |X σ|) ≤ M) :
    |F.mean f X| ≤ M := by
  refine le_of_tendsto (mean_tendsto hν hρ hf.toCompactSource hf.nonneg hx hd).abs ?_
  filter_upwards [hm] with n hn
  refine le_trans ?_ hn
  rw [Price.mean_eq,Price.mean_eq,abs_div,abs_of_pos (Price.mass_pos ..)]
  refine div_le_div_of_nonneg_right (abs_integral_le_integral_abs.trans_eq ?_)
    (Price.mass_pos ..).le
  simp only [abs_mul,abs_of_pos (Price.weight_pos ..)]

end Frame

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Insertion
end
