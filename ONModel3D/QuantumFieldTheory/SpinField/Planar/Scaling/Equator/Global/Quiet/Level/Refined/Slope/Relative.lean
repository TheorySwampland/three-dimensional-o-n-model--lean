module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Slope.Integral
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Slice.Value
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Sample
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The relative entropy on every longitude is that of the same
physical tube. Add back the known relative secant only once. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Slope

open Set Filter MeasureTheory Real
open Refined.Latitude (belt widths)
open Refined.Bow (pitch)
open Loop (patch Weight)
open scoped Topology

open UniqueCFT.Modular.Inclusion (Ground)
open UniqueCFT.Entropy.Pulse (planeNet)
open Refined.Reading (roll angle arcMean)
open Refined.Latitude (tubeCost)
open Loop.Ratio (radius)

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {ξ : ℝ → H} {T Δ : ℝ} {F : ℝ → ℝ}
    {B : ℕ} {t η : ℝ × ℝ → ℝ} {z : ℝ × ℝ}


def tube (G : Ground H) (x : H) (η : ℝ × ℝ → ℝ) (j : ℕ) (z : ℝ × ℝ) :=
  -(2*π)/mesh false j * (η z*tubeCost G x z.1 z.2 (mesh true j) -
    η z*tubeCost G x z.1 z.2 (mesh false j))

theorem rolled (hg : Corner.Rotations G ξ) (hz : z ∈ patch) (T s h : ℝ) :
    Corner.Mix.reading (Table.net G z (roll s (Physical.arc 0 h (radius z)))) (ξ T) G.vacuum =
      tubeCost G (ξ T) z.1 z.2 h := by
  obtain ⟨U,hx,hv,he⟩ := Reading.stable hg hz T s
  have hw := Cap.Window.arc (ratio_mem hz) 0 h
  change _ = Corner.Mix.reading (Table.net G z (Physical.arc 0 h (radius z))) (ξ T) G.vacuum
  rw [he _ hw.open_set (Metric.isBounded_ball.subset hw.inside),Corner.Shape.reading_fixed U hx hv]

theorem split (hg : Corner.Rotations G ξ) (hz : z ∈ patch) (T : ℝ) (t : ℝ × ℝ → ℝ)
    {n : ℕ} (hn : 0 < n) (h : ℝ) :
    arcMean n (Dyadic.region G (ξ T) t z) (radius z) h =
      arcMean n (Slice.entropy G (ξ T) t z) (radius z) h + tubeCost G (ξ T) z.1 z.2 h := by
  simp only [arcMean,Reading.average,Slice.entropy,rolled hg hz,Finset.sum_sub_distrib,
    Finset.sum_const,Finset.card_range,nsmul_eq_mul,Nat.cast_mul,Nat.cast_ofNat]
  field_simp
  ring

theorem focus_integral (hw : Weight η) (hs : tsupport η ⊆ patch) (p : Corner.Polar G (ξ T))
    (F : ℝ → ℝ) (Δ : ℝ) :
    (∫ z, Dyadic.radial (focus G ξ F Δ T) η z) + (∫ z, Latitude.radial G (ξ T) η z) =
      (∫ z, Dyadic.radial (capEnergy F Δ T) η z) := by
  have hc := continuous_capEnergy F Δ T
  have hi : Integrable (Dyadic.radial (capEnergy F Δ T) η) := by
    refine ((hw.integrable_latitude hs hc).sub (Dyadic.split hw hs hc).1).congr
      (.of_forall fun _ => ?_)
    exact add_sub_cancel_left _ _
  rw [← eq_sub_iff_add_eq,← integral_sub hi (Latitude.radial_integrable p hw hs)]
  refine integral_congr_ae (.of_forall fun z => ?_)
  by_cases hz : z ∈ tsupport η
  · have hr : z.2 ∈ domain :=
      ⟨by linarith only [(hs hz).2.1],by linarith only [(hs hz).2.2]⟩
    rw [Dyadic.radial,focus_eq p hr]
    change 2*sin z.1 * (capEnergy F Δ T z.2 - Corner.disk G (ξ T) z.2)*fderiv ℝ η z (0,1) =
      Dyadic.radial _ _ _ - Latitude.radial _ _ _ _
    rw [Dyadic.radial,Latitude.radial]
    ring
  simp [Dyadic.radial,Latitude.radial,fderiv_of_notMem_tsupport ℝ hz]

variable [TopologicalSpace.SeparableSpace H]

theorem tube_integral (hw : Weight η) (hs : tsupport η ⊆ patch) (p : Corner.Polar G (ξ T))
    (hg : Corner.Rotations G ξ) (q : Seamless (planeNet G.net)) :
    ∀ᶠ j in atTop, Integrable (tube G (ξ T) η j) ∧
      (∫ z, tube G (ξ T) η j z) = Latitude.secant G (ξ T) η (mesh false j) := by
  have hh := Latitude.eventually_short one_pos le_rfl
  filter_upwards [(shrinks true).eventually hh,(shrinks false).eventually hh] with j h₁ h₂
  have hi := h₁.weighted p hg q hw hs
  have hj := h₂.weighted p hg q hw hs
  refine ⟨(hi.sub hj).const_mul _,?_⟩
  simp only [tube,integral_const_mul,integral_sub hi hj]
  rfl

theorem tube_limit (hw : Weight η) (hs : tsupport η ⊆ patch) (p : Corner.Polar G (ξ T))
    (hg : Corner.Rotations G ξ) (q : Seamless (planeNet G.net)) :
    Tendsto (fun j => ∫ z, tube G (ξ T) η j z) atTop (𝓝 (∫ z, Latitude.radial G (ξ T) η z)) :=
  ((Latitude.secant_limit p hg q hw hs).comp (shrinks false)).congr'
    ((tube_integral hw hs p hg q).mono fun _ h => h.2.symm)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Slope
end
