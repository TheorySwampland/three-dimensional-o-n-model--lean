module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Slope.Pitch
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Relative
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Dyadic.Weight
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith

/-! Extend the signed cap profile by zero outside a fixed
compact subinterval of the northern hemisphere. On the relevant
radii the extension is exactly the physical excess. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Slope

open Set Filter MeasureTheory Real
open Refined.Latitude (belt widths)
open Refined.Bow (pitch)
open Loop (patch Weight)
open scoped Topology

open UniqueCFT.Modular.Inclusion (Ground)

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {ξ : ℝ → H} {T Δ : ℝ} {F f : ℝ → ℝ}
    {B : ℕ} {e : Bool} {η : ℝ × ℝ → ℝ}

def domain := Icc (2/5:ℝ) (3/5)

structure Local (f : ℝ → ℝ) : Prop where
  measurable : Measurable f
  bounded : ∃ C, ∀ r, |f r| ≤ C
  integrable : Integrable f

def focus (G : Ground H) (ξ : ℝ → H) (F : ℝ → ℝ) (Δ T : ℝ) :=
  domain.indicator fun r => capEnergy F Δ T r - Latitude.base G (ξ T) r 0

theorem focus_eq (p : Corner.Polar G (ξ T)) {r : ℝ} (hr : r ∈ domain) :
    focus G ξ F Δ T r = excess G ξ F Δ T r := by
  have he : r ∈ Icc (1/4:ℝ) 1 :=
    ⟨by linarith only [hr.1],by linarith only [hr.2]⟩
  rw [focus,indicator_of_mem hr,Latitude.base,Corner.Shape.value_zero Latitude.local_room.toZone he G p.unit]
  rfl

theorem exists_local (p : Corner.Polar G (ξ T)) (F : ℝ → ℝ) (Δ : ℝ) :
    Local (focus G ξ F Δ T) := by
  have ho := (Latitude.ordered p).rising 0
  have h₀ : Measurable (capEnergy F Δ T) := by unfold capEnergy; fun_prop
  have hm : Measurable (focus G ξ F Δ T) :=
    (h₀.sub ho.mono.measurable).indicator measurableSet_Icc
  have ht : IsCompact domain := isCompact_Icc
  have hc : ContinuousOn (capEnergy F Δ T) domain :=
    (continuous_capEnergy F Δ T).mono (Icc_subset_Icc le_rfl (by norm_num))
  obtain ⟨C,hC⟩ := ht.exists_bound_of_continuousOn hc
  have hi : IntegrableOn (fun r => capEnergy F Δ T r - Latitude.base G (ξ T) r 0) domain :=
    (hc.integrableOn_compact ht).sub ((ho.mono.monotoneOn _).integrableOn_isCompact ht)
  refine ⟨hm,⟨max 0 (C+Latitude.size G (ξ T)),fun r => ?_⟩,
    hi.integrable_indicator measurableSet_Icc⟩
  unfold focus
  by_cases hr : r ∈ domain
  · rw [indicator_of_mem hr]
    exact (abs_sub ..).trans ((add_le_add (show |capEnergy F Δ T r| ≤ C from hC r hr)
      (by rw [abs_of_nonneg (ho.nonneg r)]; exact ho.bound r)).trans (le_max_right ..))
  rw [indicator_of_notMem hr,abs_zero]
  exact le_max_left ..

theorem shift_measurable (B : ℕ) (e : Bool) (j : ℕ) : Measurable (shift B e j) := by
  unfold shift Bow.pitch Bow.tilt Bow.distance
  fun_prop

theorem shifted (B : ℕ) (e : Bool) :
    ∀ᶠ j in atTop, ∀ z ∈ patch,
      z.2 + shift B e j z.1 ∈ domain ∧ z.2 - shift B e j z.1 ∈ domain := by
  filter_upwards [shift_bounds B e,small e (by norm_num : (0:ℝ) < 1/1000)] with j hj hh z hz
  obtain ⟨h₁,h₂⟩ := hj _ hz.1
  constructor <;> constructor <;> linarith only [hz.2.1,hz.2.2,hh.1,hh.2,h₁,h₂]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Slope
end
