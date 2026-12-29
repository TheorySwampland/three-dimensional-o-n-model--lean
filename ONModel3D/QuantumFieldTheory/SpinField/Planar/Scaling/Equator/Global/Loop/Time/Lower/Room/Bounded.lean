module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Room.Sample
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Exterior
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Enlargement
public import UniqueCFT.Geometry.Pulse.NotchBox
public import UniqueCFT.Geometry.Pulse.FlatChannel
import Mathlib.Tactic.Linarith

/-! Transfer a measured aperture price using only strictly separated bounded windows. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower

namespace Room

open Set Real Filter
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Contact (test)
open Arm.Slot.Step.Jump
open StatisticalMechanics
open NonGaussian (betaChi)
open scoped Pointwise

open MeasureTheory Metric PulseWord.Algebra
open UniqueCFT.Geometry.Pulse (above rectangle open_rectangle bounded_rectangle)
open UniqueCFT.Geometry.Wedge (Net)
open UniqueCFT.Entropy.Pulse (planeNet)
open Isolated (ExteriorFinite)
open scoped ENNReal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {Ω : H} {N : Net H} {M : Set ℂ → VonNeumannAlgebra H}
  {t : ℕ → ℝ} {U : Ultrafilter ℕ} {V : Filter Light.Index} [V.NeBot]
  {ν : ProbabilityMeasure (SpinConfiguration 2)} {W D w h K : ℝ} {X Y B C : Set ℂ}

theorem collar (W D : ℝ) (hc : closure C ⊆ above 0) :
    ∃ F : Set ℂ, IsOpen F ∧ Sweep.Window F ∧ closure (Flat.bottom W D) ⊆ F ∧
      Disjoint (closure F) (closure C) := by
  have hi : closure (Flat.bottom W D) ⊆ (closure C)ᶜ := by
    have he : closure (Flat.bottom W D) ⊆ {z : ℂ | z.im ≤ 0} :=
      closure_minimal (fun z hz => (show z.im < 0 from hz.2).le)
        (isClosed_le Complex.continuous_im continuous_const)
    exact fun z hz hu => (show z.im ≤ 0 from he hz).not_gt (hc hu)
  have hb := (Flat.window_bottom W D).bounded
  obtain ⟨d,hd,he⟩ := hb.isCompact_closure.exists_cthickening_subset_open
    isClosed_closure.isOpen_compl hi
  refine ⟨thickening d (closure (Flat.bottom W D)),isOpen_thickening,
    ⟨isOpen_thickening.measurableSet,hb.closure.thickening⟩,
    self_subset_thickening hd _,Set.disjoint_left.mpr fun z hz => he ?_⟩
  exact closure_minimal (thickening_subset_cthickening _ _) isClosed_cthickening hz

theorem bounded (hν : IsFreeBoundaryState betaChi ν)
    (ht : Tendsto t U atTop) (hV : V ≤ Light.mesh U) (hΩ : ‖Ω‖ = 1) (hm : PlanarLocal M)
    (hp : Pairs Ω M t V) (he : Enlargement Ω M t V)
    (hw : w ≤ W) (hh : h ≤ D)
    (hk : ∀ᶠ N : ℝ in atTop,
      Flat.one (Plane.entropy ν) (N*W) (N*D) (N*w) (N*h) ≤ K)
    (hx : IsOpen X) (hX : Sweep.Window X) (hy : IsOpen Y) (hY : Sweep.Window Y)
    (hb : IsOpen B) (hB : Sweep.Window B)
    (hi : X ⊆ Flat.bar w h) (hd : Disjoint B (Flat.top W D))
    (hgap : Disjoint (closure X) (closure B)) (hxy : closure X ⊆ Y)
    (hj : closure Y ⊆ C) (hc : closure C ⊆ above 0)
    (hf : FiniteInfo Ω (M Y) (M C).commutant) :
    mutualInfo Ω (M X) (M B) - mutualInfo Ω (M Y) (M C).commutant ≤ K := by
  obtain ⟨F,hF,hF',hcf,hfd⟩ := collar W D hc
  have hle : M F ≤ (M C).commutant :=
    hm.locality (hfd.mono subset_closure subset_closure)
  have hhi := hf.mutual_mono hΩ hle
  have hsep := hfd.symm.mono_left (hj.trans subset_closure)
  by_contra! hn
  let δ := (mutualInfo Ω (M X) (M B) - mutualInfo Ω (M Y) (M C).commutant - K)/4
  have hδ : 0 < δ := by unfold δ; linarith only [hn]
  obtain ⟨ω,hω,hk'⟩ := sample hν ht hw hh hk hδ
  have h₁ := (hp ω hω hx hX hb hB hgap).lower (Light.Patch.positive _ _)
    (Light.Patch.normalized _ _) (hp.finite hV ht hΩ hx hX hb hB hgap) (sub_lt_self _ hδ)
  have h₂ := he.upper hp hV ht hΩ hω hX (Flat.window_bottom ..)
    hy hY hF hF' hxy hcf hsep (hhi.trans_lt (lt_add_of_pos_right _ hδ))
  obtain ⟨p,hu,hv,hs⟩ := (h₁.and (h₂.and ((hk' hX hi hB hd).filter_mono hV))).exists
  change mutualInfo Ω (M X) (M B) - δ < Light.Patch.cost (test t ω X) (test t ω B) p at hu
  unfold δ at hu hv hs
  linarith only [hn,hu,hv,hs]

end Room

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower
end
