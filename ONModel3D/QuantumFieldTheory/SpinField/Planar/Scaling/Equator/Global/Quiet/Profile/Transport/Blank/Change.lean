module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Transport.Blank.Source
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The change of the central aperture is an annular magnetic leg. Its
amplitude gains one power of the aperture under a special conformal motion. -/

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

def edgeLeg (b : ℝ) (i : Fin 3) (f : Point 2 → ℝ) (x : Point 2) :=
  f x * fderiv ℝ (Insertion.cut b) x ((special i).value x)

theorem variation_blank (h : Regular B D M f ω) (F : Frame) (b : ℝ) (i : Fin 3) :
    variation F (special i) (F.blank b 0 f) ω =
      F.blank b 0 (variation F (special i) f ω) + edgeLeg b i f := by
  have he : F.blank b 0 f = f - f * Insertion.cut b := by
    funext x
    rw [blank_factor,Pi.sub_apply,Pi.mul_apply,mul_sub,mul_one]
  funext x
  have hf := h.smooth.differentiable one_ne_zero x
  have hc := (cut_smooth b).differentiable (by simp) x
  rw [he,Pi.add_apply,variation,blank_factor,variation,edgeLeg,fderiv_sub hf (hf.mul hc),
    fderiv_mul hf hc]
  simp only [Pi.sub_apply,Pi.mul_apply,_root_.sub_apply,_root_.add_apply,_root_.smul_apply,
    smul_eq_mul]
  ring

theorem edge_support (hu : 0 < u) (hx : edgeLeg u i f x ≠ 0) :
    u ≤ ‖x‖ ∧ ‖x‖ ≤ 4*u := by
  have hd : fderiv ℝ (Insertion.cut u) x ≠ 0 := fun he => hx (by simp [edgeLeg,he])
  constructor
  · by_contra! he
    have hv : Insertion.cut u =ᶠ[𝓝 x] fun _ => 1 := by
      filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds he] with y hy
      exact cut_one hu (le_of_lt hy)
    exact hd (by rw [hv.fderiv_eq]; simp)
  by_contra! he
  have hv : Insertion.cut u =ᶠ[𝓝 x] fun _ => 0 := by
    filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds he] with y hy
    exact cut_zero hu (le_of_lt hy)
  exact hd (by rw [hv.fderiv_eq]; simp)

theorem edge_annular (F : Frame) (hu : 0 < u) (i : Fin 3) (f : Point 2 → ℝ) :
    Annular F u 0 (edgeLeg u i f) := by
  intro x hx
  rw [Frame.position_zero,dist_zero_right]
  obtain ⟨hl,hh⟩ := edge_support hu hx
  constructor <;> linarith only [hl,hh,hu]

theorem edge_compact (h : Regular B D M f ω) (u : ℝ) (i : Fin 3) :
    CompactSource (edgeLeg u i f) := by
  have hc : Continuous (edgeLeg u i f) := h.smooth.continuous.mul
    (((cut_smooth u).continuous_fderiv (by simp)).clm_apply (value_continuous (special i)))
  have he : HasCompactSupport (edgeLeg u i f) := h.compact.mul_right
  exact ⟨hc.integrable_of_hasCompactSupport he,he⟩

theorem special_value_bound (hu : 0 < u) (hx : ‖x‖ ≤ 4*u) (i : Fin 3) :
    ‖(special i).value x‖ ≤ 160*u^2 := by
  apply (pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ 160*u^2)).mpr
  intro j
  rw [Real.norm_eq_abs,special_value]
  have he := quadratic_change hx (show ‖(0 : Point 2)‖ ≤ 4*u by rw [norm_zero]; positivity)
    (by simpa using hx : ‖x-(0:Point 2)‖ ≤ 4*u) i j
  have hz : Velocity.quadratic i 0 j = 0 := by simp [Velocity.quadratic]
  rw [hz,sub_zero] at he
  exact he.trans_eq (by ring)

theorem edge_bound (hf : PositiveSource f B) (hk : Edge K) (hK : 0 < K) (hu : 0 < u)
    (i : Fin 3) (x : Point 2) :
    |edgeLeg u i f x| ≤ B * (160*K*u) := by
  have hb := (hf.range x).1.trans (hf.range x).2
  by_cases hx : edgeLeg u i f x = 0
  · rw [hx,abs_zero]; positivity
  have hl : LipschitzWith ⟨K/u,(div_pos hK hu).le⟩ (Insertion.cut u) :=
    LipschitzWith.of_dist_le_mul fun y z => by rw [Real.dist_eq,dist_eq_norm]; exact hk _ hu y z
  rw [edgeLeg,abs_mul,abs_of_nonneg (hf.range x).1,← Real.norm_eq_abs]
  refine mul_le_mul (hf.range x).2 (((fderiv ℝ (Insertion.cut u) x).le_opNorm _).trans ?_)
    (norm_nonneg _) hb
  exact (mul_le_mul (norm_fderiv_le_of_lipschitz ℝ hl)
    (special_value_bound hu (edge_support hu hx).2 i) (norm_nonneg _) (div_pos hK hu).le).trans_eq (by
      change K/u*(160*u^2) = _
      field_simp)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Transport.Ward
end
