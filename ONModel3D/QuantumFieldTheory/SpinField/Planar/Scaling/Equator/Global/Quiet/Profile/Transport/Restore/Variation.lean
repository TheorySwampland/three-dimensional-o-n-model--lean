module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Transport.Blank.Scalar
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Single.Point.Pair
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Special variation vanishes to first order at the origin. Even for a
shrinking central hole the bound on its edge improves with the radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Transport.Ward

open Critical NonGaussian Filter MeasureTheory StatisticalMechanics Real Set
open Stress.Fixed
open QFTInfra.Foundation (Point)
open QFTInfra.LatticeMaximalCorrelation (shift)
open Insertion (Frame PositiveSource CompactSource cut cut_mem cut_one cut_zero)
open Rigid.Special.Source.Insertion (bulk cov)
open scoped Topology

variable {F : Frame} {a : Velocity} {x y o : Point 2} {i : Fin 3}
    {f ω : Point 2 → ℝ} {B L D u v r M K H : ℝ}

open Equator.Quiet.Profile.Price (Paid)
open QFTInfra.LatticeMaximalCorrelation (shift_sub)
open Selection.Observation.Estimate.Discrete (Raw)
open Equator.Window.Ramp.Budget.Plan.Scale (State)
open Rigid.Special.Source.Insertion (point_bounded)

variable {ν : State} {g : Gauge F.ν B} {c : Costs F.ν}
    {U : Raw} {z : Site} {d b e A : ℝ} {X Y : Observable}

open Rigid.Special.Source.Insertion (mean_smul mean_sub mean_add Density)
open Rigid.Special.Source.Lattice (siteAt site_measurable cell_change)
variable {Z : Observable} {ι : Type} {S T : Point 2 → Observable}

open Selection.Speed (spacing)
open Construction.Displacement (step)
open QFTInfra.LatticeMaximalCorrelation renaming shift → translateMark

variable {I : Finset Site} {j : Fin 3} {w : Site} {χ : Site → ℝ}

open Insertion (cut_scale cut_smooth cut_compact Edge)
variable {p q v₀ : Point 2} {C J : ℝ}

open Insertion (Pricing Rate expense)
open Equator.Quiet.Profile.Price (Exponential Hole)
variable {P : Pricing F.ν B} {q₀ : Hole} {G : Point 2 → ℝ}

open Rigid.Special.Final.Single (Points)
open QFTInfra.LatticeMaximalCorrelation (shift_zero)
variable {n : ℕ} {N R : ℝ}

def variationCost (B D H R : ℝ) := D*(160*R^2)+H*(2*R)*B

theorem variation_le (hf : Regular B D M f ω) (hd : 0 ≤ D) (hs : Slope F.ν H)
    (hR : 0 < R) (hx : ‖x‖ ≤ R) (i : Fin 3) :
    |variation F (special i) f ω x| ≤ variationCost B D H R := by
  have hl : LipschitzWith ⟨D,hd⟩ f :=
    LipschitzWith.of_dist_le_mul fun x y => by rw [Real.dist_eq]; exact hf.slope x y
  have hv := special_value_bound hR (hx.trans (by linarith only [hR] : R ≤ 4*R)) i
  have he := ((fderiv ℝ f x).le_opNorm ((special i).value x)).trans
    (mul_le_mul (norm_fderiv_le_of_lipschitz ℝ hl) hv (norm_nonneg _) hd)
  have hh := hs.positive
  unfold variation variationCost
  refine (abs_sub ..).trans (add_le_add ?_ ?_)
  · rw [abs_neg,← Real.norm_eq_abs]
    exact he
  rw [abs_mul,abs_mul,special_weight,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2),
    abs_of_nonneg (hf.range x).1]
  exact mul_le_mul (mul_le_mul (hs.bound _) (mul_le_mul_of_nonneg_left (coord hx _) zero_le_two)
    (by positivity) hh.le) (hf.range x).2 (hf.range x).1 (by positivity)

theorem variation_far (hf : Regular B D M f ω) (F : Frame) (i : Fin 3) (hx : D < ‖x‖) :
    variation F (special i) f ω x = 0 := by
  have he : f =ᶠ[𝓝 x] fun _ => 0 := by
    filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hx] with y hy
    exact hf.support y (le_of_lt hy)
  simp [variation,hf.support _ hx.le,he.fderiv_eq]

theorem variation_same (hf : Regular B D M f ω) (F : Frame) (i : Fin 3)
    (hu : 0 < u) (hx : 4*u < ‖x‖) :
    variation F (special i) (F.blank u 0 f) ω x = variation F (special i) f ω x := by
  have he : edgeLeg u i f x = 0 := Classical.byContradiction fun hn =>
    hx.not_ge (edge_support hu hn).2
  rw [variation_blank hf,Pi.add_apply,he,blank_factor,cut_zero hu hx.le,sub_zero,mul_one,add_zero]

def neighbourhood (B D H K : ℝ) := variationCost B D H (10^8) + B*(160*K)

theorem variation_near (hf : Regular B D M f ω) (hd : 0 ≤ D) (hs : Slope F.ν H)
    (hk : Edge K) (hK : 0 < K) (hu : u ∈ Ioc (0:ℝ) 1) (hx : ‖x‖ ≤ 10^8*u)
    (i : Fin 3) :
    |variation F (special i) f ω x| ≤ neighbourhood B D H K*u ∧
      |variation F (special i) (F.blank u 0 f) ω x| ≤ neighbourhood B D H K*u := by
  have hb := (hf.range x).1.trans (hf.range x).2
  have hp := hu.1
  have hh := variation_le hf hd hs (by positivity) hx i
  have he : variationCost B D H (10^8*u) ≤ variationCost B D H (10^8)*u := by
    unfold variationCost
    have hv : u^2 ≤ u := by nlinarith only [hp,hu.2]
    linarith only [mul_le_mul_of_nonneg_left hv hd]
  have h₁ := hh.trans he
  unfold neighbourhood
  constructor
  · rw [add_mul]
    exact h₁.trans (le_add_of_nonneg_right (by positivity))
  rw [variation_blank hf,Pi.add_apply]
  refine (abs_add_le ..).trans ?_
  rw [blank_factor,abs_mul,abs_of_nonneg (sub_nonneg.mpr (cut_mem _ _).2),add_mul]
  exact add_le_add ((mul_le_of_le_one_right (abs_nonneg _)
    (sub_le_self _ (cut_mem _ _).1)).trans h₁)
    ((edge_bound hf.source hk hK hp i x).trans_eq (by ring))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Transport.Ward
end
