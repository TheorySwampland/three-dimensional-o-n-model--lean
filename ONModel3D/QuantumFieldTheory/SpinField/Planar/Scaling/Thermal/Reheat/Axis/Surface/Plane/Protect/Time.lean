module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Local
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Prepared
import UniqueCFT.Conformal.Domain.Trace

/-! A real time interval determines an upper time orbit. The same
argument permits insertion of a reading commuting on that interval. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Protect

open Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Equator.Loop.Time Equator.Loop.Time.Light
open Equator.Plane.Bridge (Config)
open Length (Band)
open scoped Topology InnerProductSpace

open UniqueCFT.Entropy
open Light.Plane (rectangle mem_rectangle)
open Ultra (operators)
open scoped ComplexInnerProductSpace

theorem enclose (χ : ℕ → Band)
    {U : Ultrafilter ℕ} {V : Ultrafilter Light.Index} (hv : (V : Filter Light.Index) ≤ Light.mesh U)
    {t : ℕ → ℝ} (ht : Tendsto t U atTop) {D : Set ℂ} (hd : Bornology.IsBounded D) :
    ∃ a b : ℂ, compactNet χ hv ht D ≤ localNet χ hv ht (rectangle a b) := by
  obtain ⟨R,hR⟩ := hd.exists_norm_le
  let a : ℂ := ⟨-R,-R⟩
  let b : ℂ := ⟨R,R⟩
  have hbox : D ⊆ rectangle a b := by
    intro x hx
    have hre := abs_le.mp ((Complex.abs_re_le_norm x).trans (hR x hx))
    have him := abs_le.mp ((Complex.abs_im_le_norm x).trans (hR x hx))
    exact mem_rectangle.mpr ⟨⟨hre.1,him.1⟩,⟨hre.2,him.2⟩⟩
  refine ⟨a,b,(compactNet_le χ hv ht).mpr ?_⟩
  intro P X hP hX
  obtain ⟨_,_,hKD,hK⟩ := hP
  exact observe_mem χ hv ht ⟨a,b,Set.Subset.rfl,hK.mono fun _ hi x hx => hbox (hKD (hi x hx))⟩ hX

variable (χ : ℕ → Band) {U : Ultrafilter ℕ} {V : Ultrafilter Light.Index}
    (hv : (V : Filter Light.Index) ≤ Light.mesh U)
    {t : ℕ → ℝ} (ht : Tendsto t U atTop)

local notation "H" => Hilbert χ hv ht
local notation "τ" => time χ hv ht
local notation "Ω" => origin χ hv ht
local notation "M" => localNet χ hv ht

def Kills (X : H →L[ℂ] H) (x : H) : Prop :=
  ∀ z : ℂ, 0 ≤ z.im → X (τ z x) = 0

theorem kills_of_interval {X : H →L[ℂ] H} {x : H} {δ : ℝ} (hδ : 0 < δ) (h : ∀ u : ℝ, |u| < δ → X (τ u x) = 0) :
    Kills χ hv ht X x := by
  intro z hz
  apply ext_inner_left ℂ
  intro y
  rw [inner_zero_right,← ContinuousLinearMap.adjoint_inner_left]
  let v := X.adjoint y
  let f (z : ℂ) := ⟪v,τ z x⟫
  have hd : DifferentiableOn ℂ f {z : ℂ | 0 < z.im} := time_holomorphic χ hv ht v x
  have hc : ContinuousOn f {z : ℂ | 0 ≤ z.im} :=
    (innerSL ℂ v).continuous.comp_continuousOn (time_continuous χ hv ht x)
  have ht' : UniqueCFT.Diamond.Domain.UpperTrace (fun u : ℝ => f u) :=
    ⟨f,hd,hc,fun _ => rfl⟩
  have hf : ∀ u : ℝ, f u = 0 := by
    refine ht'.scalar (neg_lt_self hδ) ?_
    intro u hu
    change ⟪X.adjoint y,τ u x⟫ = 0
    rw [ContinuousLinearMap.adjoint_inner_left,h u (abs_lt.mpr hu),inner_zero_right]

  have hb (w : ℂ) (hw : 0 ≤ w.im) : ‖f w‖ ≤ ‖v‖ * ‖x‖ := by
    have hm := ((τ w).le_of_opNorm_le (time_norm χ hv ht hw) x).trans_eq (one_mul _)
    exact (norm_inner_le_norm v _).trans (mul_le_mul_of_nonneg_left hm (norm_nonneg _))
  exact Light.Sector.upper_unique (g := fun _ => 0) hd (differentiableOn_const _) hc
    continuousOn_const hb (fun _ _ => le_rfl) hf hz

theorem kills_origin {X : H →L[ℂ] H} (h : X Ω = 0) : Kills χ hv ht X Ω := by
  intro z hz
  rw [time_origin χ hv ht hz,h]

theorem delay {X : H →L[ℂ] H} {x : H} (h : Kills χ hv ht X x) {w : ℂ} (hw : 0 ≤ w.im) :
    Kills χ hv ht X (τ w x) := by
  intro z hz
  change X ((τ z * τ w) x) = 0
  rw [← time_add χ hv ht hz hw]
  exact h _ (add_nonneg hz hw)


theorem insert {X : H →L[ℂ] H} {x : H} (h : Kills χ hv ht X x) {δ : ℝ} (hδ : 0 < δ) (Y : H →L[ℂ] H)
    (hc : ∀ u : ℝ, |u| < δ → Commute X (τ (u:ℂ) * Y * τ (-(u:ℂ)))) :
    Kills χ hv ht X (Y x) := by
  apply kills_of_interval χ hv ht hδ
  intro u hu
  have htr : τ (-(u:ℂ)) * τ (u:ℂ) = 1 := by
    rw [← time_add χ hv ht (by simp) (by simp),neg_add_cancel,time_zero]
  have he := DFunLike.congr_fun (hc u hu).eq (τ u x)
  change X (((τ (u:ℂ) * Y * τ (-(u:ℂ))) * τ u) x) =
    (τ (u:ℂ) * Y * τ (-(u:ℂ))) (X (τ u x)) at he
  rw [mul_assoc,htr,mul_one,h _ (by simp),map_zero] at he
  exact he

/-- Real-time commutation of horizontally separated rectangles in a
neighborhood of zero. -/
def Axial : Prop :=
  ∀ a b c d : ℂ, b.re < c.re → ∃ δ : ℝ, 0 < δ ∧
    ∀ u : ℝ, |u| < δ →
      ∀ X ∈ M (rectangle a b), ∀ Y ∈ M (rectangle c d),
        Commute X (τ (u : ℂ) * Y * τ (-(u : ℂ)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Protect
end
