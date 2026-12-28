module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior.Signal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Mixing.Tested

/-! Switch from signed dyadic times to physical distances. A point
vector at each positive distance is specified on the same plane
independently of the support of the probe. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior

open MeasureTheory Filter StatisticalMechanics PhaseDiagram
open Stress.Fixed (Observable IsBoundedObservable prediction)
open Wall (vacuum)
open NonGaussian (betaChi)
open scoped Topology

open Selection.Threshold (Fiber)
open Detection.Positive (Family sample)
open Detection.Positive.Axial (shifted)
open Detection.Positive.Cross (Frame Space wave)
open Detection.Mixing (borel Advances Priced Tested Projection)
open scoped InnerProductSpace

variable {ι : Type*} {l : Filter ι} {N p q : ι → ℕ} {P : Fiber}
    {C D : Frame P l} {K : Family N Detection.Positive.Axial.width}
    {d a b y s t : ℝ} {x v : P.E} {ξ : ℝ → P.E}

def PointField (C : Frame P l) (ξ : ℝ → P.E) (d : ℝ)
    (K : Family N Detection.Positive.Axial.width) : Prop :=
  ∀ a : ℝ, 0 < a → PlaneLimit C d K a (ξ a)

theorem field_of_integer (A : ℝ → Frame P l) (hn : Tendsto N l atTop)
    (hd : ∀ m : ℤ, PlaneLimit (A ((2:ℝ)^m)) d K ((2:ℝ)^m) (((2:ℝ)^m)^(-d) • v))
    (ht : ∀ (m : ℤ) (b : ℝ), (2:ℝ)^m < b → ∀ k : ι → ℕ,
      Tendsto (fun i => (k i : ℝ) / N i) l (𝓝 (b-(2:ℝ)^m)) →
        Advances (A ((2:ℝ)^m)) C k (((2:ℝ)^m)^(-d) • v) (ξ b)) :
    PointField C ξ d K := by
  intro b hb
  obtain ⟨n,hn'⟩ := exists_pow_lt_of_lt_one hb (by norm_num : (2:ℝ)⁻¹ < 1)
  have he : (2:ℝ)^(-(n:ℤ)) < b := by rwa [zpow_neg,zpow_natCast,← inv_pow]
  exact (hd _).later hn (by positivity) he (ht _ _ he)

theorem weak_signal {V : ι → Space} {Y : ℕ × ι → Space} {A : ℝ}
    (h : Projection C V x) (hv : ∀ᶠ i in l, ‖V i‖ ≤ A)
    (hy : Tendsto (fun z : ℕ × ι => dist (Y z) (C.lift z.2 v)) (atTop.curry l) (𝓝 0)) :
    Tendsto (fun z : ℕ × ι => ⟪V z.2,Y z⟫_ℝ) (atTop.curry l) (𝓝 ⟪x,v⟫_ℝ) := by
  have hs : Tendsto Prod.snd ((atTop : Filter ℕ).curry l) l :=
    tendsto_snd.mono_left curry_le_prod
  refine ((h v).comp hs).congr_dist ?_
  have hh := hy.const_mul A
  rw [mul_zero] at hh
  refine squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_ hh
  filter_upwards [hs.eventually hv] with z hz
  dsimp only [Function.comp_apply]
  rw [dist_comm,Real.dist_eq,← inner_sub_right,dist_eq_norm]
  exact (abs_real_inner_le_norm ..).trans (mul_le_mul_of_nonneg_right hz (norm_nonneg _))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior
