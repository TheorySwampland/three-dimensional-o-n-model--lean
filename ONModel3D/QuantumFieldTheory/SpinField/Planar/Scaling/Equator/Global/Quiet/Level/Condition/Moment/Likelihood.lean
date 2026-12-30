module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Condition.Moment.Reference
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Condition.Moment.Tame
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Condition.Cut.Split
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Condition.Field.Pressure
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! The density relative to a free window depends only on the
exterior when the field vanishes throughout the window. Adding
back the local field has controlled exponential moments. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Condition.Moment

open Finset MeasureTheory StatisticalMechanics
open LayerBridge.Exterior (read continuous_read)
open PhaseDiagram.XY.Current (internalBonds mem_internal)
open Equator.Prior.Volume (Config Weight mean_of_depends bond)
open Equator.Prior.Sheet (Tame)
open NonGaussian (betaChi)
open Current.Twist (action continuous_action)
open LeeYang (projection continuous_projection partition partition_pos)
open Sphere.Probe.Box (pair)
open Turn (tilted ensemble integral_tilted)

variable {Λ I D : Finset Site} {a b : ↥Λ → ℝ} {t : ℝ}

theorem erased (hI : neighborhood I ⊆ D) (hD : D ⊆ Λ)
    (hz : ∀ i : ↥Λ, i.val ∈ D → a i = 0) :
    DependsOn (fun σ => (tilted a).f σ / (free D).f σ) (↑(Λ \ I) : Set Site) := by
  let H (σ : Config) := (∑ e ∈ internalBonds Λ \ internalBonds D, betaChi * bond σ e) +
    ∑ i ∈ Λ, Cut.extend a i * (σ i).val 0
  have hi : internalBonds D ⊆ internalBonds Λ := fun _ he =>
    mem_internal.mpr ⟨hD (mem_internal.mp he).1,hD (mem_internal.mp he).2⟩
  have hk (σ : Config) : (tilted a).f σ / (free D).f σ =
      Real.exp (H σ) * partition (action D 0) / partition (action Λ a) := by
    have h₀ (i : Site) : Cut.extend (0 : ↥D → ℝ) i = 0 := by simp [Cut.extend]
    rw [free,Cut.tilted_part,Cut.tilted_part,Cut.part,Cut.part,div_div_div_comm]
    simp only [h₀,zero_mul,sum_const_zero,add_zero]
    rw [← sum_sdiff hi,show ∀ x y z : ℝ, x+y+z = x+z+y by intros; ring,Real.exp_add]
    unfold H
    have hp := (partition_pos (continuous_action a)).ne'
    field_simp
  intro σ τ h
  have hh : H σ = H τ := by
    refine congrArg₂ (· + ·) (sum_congr rfl fun e he => ?_) (sum_congr rfl fun i hi => ?_)
    · obtain ⟨hΛ,hn⟩ := mem_sdiff.mp he
      have he' : e ∉ incidentBonds I := fun h =>
        hn (mem_internal.mpr ⟨hI (endpoints_mem h).1,hI (endpoints_mem h).2⟩)
      obtain ⟨h₁,h₂⟩ := not_or.mp (mt mem_incident.mpr he')
      rw [bond,bond,h _ (mem_sdiff.mpr ⟨(mem_internal.mp hΛ).1,h₁⟩),
        h _ (mem_sdiff.mpr ⟨(mem_internal.mp hΛ).2,h₂⟩)]
    by_cases hx : i ∈ I
    · have hz' : Cut.extend a i = 0 := (dite_eq_left hi).trans
        (hz ⟨i,hi⟩ (hI (subset_neighborhood I hx)))
      rw [hz',zero_mul,zero_mul]
    rw [h i (mem_sdiff.mpr ⟨hi,hx⟩)]
  dsimp only
  rw [hk,hk,hh]

def tilt (a b : ↥Λ → ℝ) (σ : Config) := projection b 0 (read Λ σ) - Tilt.rise a b

theorem continuous_tilt (a b : ↥Λ → ℝ) : Continuous (tilt a b) :=
  ((continuous_projection b 0).comp (continuous_read _)).sub continuous_const

theorem tilt_law (a b : ↥Λ → ℝ) (σ : Config) :
    (tilted (a+b)).f σ = Real.exp (tilt a b σ) * (tilted a).f σ := by
  have ha := partition_pos (continuous_action a)
  have hab := partition_pos (continuous_action (a+b))
  simp only [tilted,Tilt.added,tilt,Tilt.rise,Real.exp_add,Real.exp_sub,
    Real.exp_log ha,Real.exp_log hab]
  field_simp

theorem tilt_ratio (a b : ↥Λ → ℝ) (σ : Config) :
    tilt a b σ = Real.log ((tilted (a+b)).dens Λ σ) - Real.log ((tilted a).dens Λ σ) := by
  have hh (u : ↥Λ → ℝ) : (tilted u).dens Λ σ = (tilted u).f σ :=
    mean_of_depends (f := (tilted u).f) (fun _ _ h =>
      congrArg (fun η => Real.exp (action Λ u η) / partition (action Λ u))
        (funext fun i => h i.val i.property)) σ
  rw [hh,hh,tilt_law,Real.log_mul (Real.exp_pos _).ne' ((tilted a).pos σ).ne',
    Real.log_exp,add_sub_cancel_right]

theorem tilt_exp (ha : 0 ≤ a) (hb : 0 ≤ b) (he : pair 0 b b ≤ 1) (ht : 0 ≤ t) :
    (∫ σ, Real.exp (t*tilt a b σ) ∂(ensemble (tilted a)).toMeasure) ≤ Real.exp (t^2) := by
  refine (integral_tilted a (F := fun η => Real.exp (t*(projection b 0 η - Tilt.rise a b)))
    (measurable_const.mul ((continuous_projection b 0).measurable.sub measurable_const)).exp).trans_le ?_
  rw [Tilt.exponential]
  exact Real.exp_le_exp.mpr ((Tilt.high ha hb ht).trans (mul_le_of_le_one_right (sq_nonneg _) he))

theorem tilt_tame (ha : 0 ≤ a) (hb : 0 ≤ b) (he : pair 0 b b ≤ 1) :
    Tame (ensemble (tilted (a+b))).toMeasure (tilt a b) (2*Real.exp (2^2)+1) (1/2) := by
  refine tame_log (continuous_tilt a b) (Real.exp_pos _).le (le_trans ?_ (tilt_exp ha hb he zero_le_two))
  rw [average,average]
  apply le_of_eq
  refine integral_congr_ae (.of_forall fun σ => ?_)
  dsimp only
  rw [tilt_law,← mul_assoc,← Real.exp_add,two_mul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Condition.Moment
end
