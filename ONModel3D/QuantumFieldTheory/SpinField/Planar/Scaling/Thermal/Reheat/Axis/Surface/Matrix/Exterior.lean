module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Matrix.Price
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Exterior

/-! Uniformly bounded remote windows give finite information for
arbitrary open exteriors after exhausting the second argument. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface

open Set Real Filter
open Equator.Loop.Time
open Lower (test_shift window_shift closure_gap_shift)
open Lower.Contact (test)
open Equator.Contact.Outer
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep UniqueCFT.Entropy.Pulse
open UniqueCFT.Geometry.Wedge (Net)
open PulseWord.Algebra
open scoped Pointwise
open Metric

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Ω : H} {M : Set ℂ → VonNeumannAlgebra H} {N : Net H}
    {b : ℕ → Length.Band} {t : ℕ → ℝ} {V : Filter Light.Index} {U : Ultrafilter ℕ}

theorem Pairs.unbounded [V.NeBot] [TopologicalSpace.SeparableSpace H]
    (h : Pairs b Ω (planeNet N) t V) (hV : V ≤ Light.mesh U)
    (hprice : Price b t U) (hΩ : ‖Ω‖ = 1) (hm : PlanarLocal (planeNet N))
    {A B : Set ℂ} (ha : IsOpen A) (ha' : Sweep.Window A) (hb : IsOpen B)
    (hd : Disjoint (closure A) (closure B)) :
    FiniteInfo Ω (planeNet N A) (planeNet N B) := by
  have he := hd.mono subset_closure subset_closure
  obtain ⟨C,hC⟩ := h.bound hV hprice hΩ ha ha' isClosed_closure hd
  refine FiniteInfo.swap ?_ hΩ (hm.locality he).symm
  refine Short.finite_of_matrices hΩ (hm.matrix A ha ha'.bounded) (hm.locality he)
    (C := C) fun {F} hF hi => ?_
  refine Short.mutual_le_of_bounded hΩ hm hb he hF hi ?_
  intro W ho hw hW
  obtain ⟨hf,hc⟩ := hC W ho ⟨ho.measurableSet,hw⟩ (hW.trans subset_closure)
  have hs := hm.locality (he.mono_right hW)
  rw [mutual_swap hΩ (hs.mono hi le_rfl)]
  rw [mutual_swap hΩ hs] at hc
  exact ((hf.swap hΩ hs).mutual_mono hΩ hi).trans hc

theorem Pairs.exterior [V.NeBot] [TopologicalSpace.SeparableSpace H]
    (h : Pairs b Ω (planeNet N) t V) (hV : V ≤ Light.mesh U)
    (hprice : Price b t U) (hΩ : ‖Ω‖ = 1) (hm : PlanarLocal (planeNet N))
    (ho : Notch.Outer (planeNet N)) :
    Isolated.ExteriorFinite Ω (planeNet N) := by
  intro X C hx hb hc hn hi
  obtain ⟨d,hd,hc'⟩ := hb.isCompact_closure.exists_cthickening_subset_open hc hi
  let P := thickening d (closure X)
  have hp : closure P ⊆ C :=
    (closure_minimal (thickening_subset_cthickening _ _) isClosed_cthickening).trans hc'
  have hn' := ho (A := P) hb.closure.thickening hc hn hp
  have hle := (anti hn').trans_eq (VonNeumannAlgebra.commutant_commutant _)
  have hsub : closure X ⊆ P := self_subset_thickening hd _
  have hd' : Disjoint (closure X) (closure (closure P)ᶜ) := by
    have h' : closure (closure P)ᶜ ⊆ Pᶜ :=
      closure_minimal (compl_subset_compl.mpr subset_closure)
        (show IsOpen P from isOpen_thickening).isClosed_compl
    exact disjoint_compl_right.mono hsub h'
  exact (h.unbounded hV hprice hΩ hm hx ⟨hx.measurableSet,hb⟩ isClosed_closure.isOpen_compl hd').mono
    hΩ le_rfl hle

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface
end
