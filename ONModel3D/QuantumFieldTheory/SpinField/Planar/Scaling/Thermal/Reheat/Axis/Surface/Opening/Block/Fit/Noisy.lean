module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Block.Fit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Block.Fit.Sign
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Unit.Gap
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Placement.Ring
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Placement.Border
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Distance.Test
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Moving.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Realization
import Mathlib.Tactic.Linarith

/-! Every compact strip and every height are chosen before the row.
The physical separation and vanishing mass guarantee admissibility
at the scale of the observation. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Block.Fit

open Critical NonGaussian Filter QFTInfra.Foundation MeasureTheory StatisticalMechanics.PhaseDiagram
open Stress.Fixed.Gap.Report (Test)
open Stress.Fixed.Construction.Displacement.Report.Layer (rect)
open Planar.Recovery (location)
open Recovery.Block.Fit (erode_subset subset_inflate outer_room margin)
open scoped Topology

variable {a z : ℕ → Spacing} {e : ℕ → Site × Site} {t : ℕ → Length.Band}
    {S : LatticeFamily} {μ : FieldLaw 2}
    {u v : Point 2} {D : Set (Point 2)} {δ : ℝ} {B : ℕ → Set Site}

private theorem cutoff (h : Reheat.Realization S t a z μ)
    {n : ℕ → ℕ} (hl : ∀ᶠ i in atTop, 16*(a i).val*n i ≤ δ)
    {θ : ℝ} (hθ : 0 < θ) : ∀ᶠ i in atTop, (n i:ℝ) * Thermal.m (t i) ≤ θ := by
  have hm := h.mass.const_mul δ
  rw [mul_zero] at hm
  filter_upwards [hl,hm.eventually_le_const hθ] with i hi he
  have ha := (a i).property
  have hn : (n i:ℝ) ≤ δ * (a i).val⁻¹ := by
    rw [← div_eq_mul_inv, le_div_iff₀ ha]
    nlinarith only [hi,mul_nonneg ha.le (Nat.cast_nonneg (α := ℝ) (n i))]
  refine (mul_le_mul_of_nonneg_right hn (m_nonneg (Length.in_band (t i).property))).trans ?_
  rw [mul_assoc]
  exact he

private theorem bounded {i : ℕ} {F : SpinConfiguration 2 → ℝ}
    (hf : Recovery.Block.Distance.Tests B i F) : Test F 1 :=
  ⟨hf.1,fun x => (abs_of_nonneg (hf.2.1 x).1).trans_le (hf.2.1 x).2⟩

theorem noisy_inner (ht : Sheet.Screen.Uniform) (h : Reheat.Realization S t a z μ) (hw : ∀ j, u j < v j)
    (hu : Tendsto (fun i => location (a i) (e i).1) atTop (𝓝 u))
    (hv : Tendsto (fun i => location (a i) (e i).2) atTop (𝓝 v))
    (hδ : 0 < δ) (hD : Recovery.Block.Placement.thin u v δ ⊆ D)
    (hg : ∀ᶠ i in atTop, ∀ x ∈ (rect (e i) : Set Site), ∀ y ∈ B i,
      δ ≤ (a i).val * ‖x-y‖) :
    Infrared.Moving.Noisy (fun i => XY.freeState (t i)) D a
      (fun i => (rect (e i) : Set Site)) (Recovery.Block.Distance.Tests B) := by
  obtain ⟨M,n,hn,hs⟩ := Recovery.Block.scale h.fine hw hu hv hδ
  have hM : ∀ᶠ i in atTop, Recovery.Layer.radius (a i) ≤ M * n i := hs.mono fun _ hi => hi.2.1
  have hl : ∀ᶠ i in atTop, 16*(a i).val*n i ≤ δ := by
    filter_upwards [hs] with i hi
    exact hi.2.2.2.2.2.2.2
  intro d hd
  obtain ⟨m,H,θ,hm,hH,hθ,hf⟩ := choose ht M hd
  obtain ⟨U,hU,hV,hv'⟩ := Recovery.Block.Placement.inner_ring h.fine hu hv hn hM hm hδ hl
  refine ⟨U,H,hU,hV.trans hD,hH,?_⟩
  filter_upwards [hs,hg,hn.eventually hf,hv',cutoff h hl hθ] with i hi hgi hi' hv'' hm'
  obtain ⟨hp,hr,_,he,hk,_,_,hl'⟩ := hi
  obtain ⟨Y,hy,hc⟩ := (hi' (t i) hm' _ _ hr he (hk _ (Nat.div_le_self _ m))).1
  refine ⟨Y,(Finset.coe_subset.mpr hy.1).trans hv'',hy.2,?_⟩
  intro F hF
  have hA := hy.1.trans (Finset.sdiff_subset.trans (erode_subset (e i) _))
  exact far (Detect.Row.of_band (t i)).free hA (subset_inflate _ _) rfl hc (bounded hF)
    (hF.2.2.mono (Recovery.Block.Unit.inner he hp hl' hgi))

theorem noisy_outer (ht : Sheet.Screen.Uniform) (h : Reheat.Realization S t a z μ) (hw : ∀ j, u j < v j)
    (hu : Tendsto (fun i => location (a i) (e i).1) atTop (𝓝 u))
    (hv : Tendsto (fun i => location (a i) (e i).2) atTop (𝓝 v))
    (hδ : 0 < δ) (hD : Recovery.Block.Placement.border u v δ ⊆ D)
    (hg : ∀ᶠ i in atTop, ∀ x ∈ (rect (e i) : Set Site)ᶜ, ∀ y ∈ B i,
      δ ≤ (a i).val * ‖x-y‖) :
    Infrared.Moving.Noisy (fun i => XY.freeState (t i)) D a
      (fun i => (rect (e i) : Set Site)ᶜ) (Recovery.Block.Distance.Tests B) := by
  obtain ⟨M,n,hn,hs⟩ := Recovery.Block.scale h.fine hw hu hv hδ
  have hM : ∀ᶠ i in atTop, Recovery.Layer.radius (a i) ≤ M * n i := hs.mono fun _ hi => hi.2.1
  have hl : ∀ᶠ i in atTop, 16*(a i).val*n i ≤ δ := by
    filter_upwards [hs] with i hi
    exact hi.2.2.2.2.2.2.2
  intro d hd
  obtain ⟨m,H,θ,hm,hH,hθ,hf⟩ := choose ht M hd
  obtain ⟨U,hU,hV,hv'⟩ := Recovery.Block.Placement.outer_ring h.fine hu hv hn hM
    (hs.mono fun _ hi => hi.2.2.1) hm hδ hl
  refine ⟨U,H,hU,hV.trans hD,hH,?_⟩
  filter_upwards [hs,hg,hn.eventually hf,hv',cutoff h hl hθ] with i hi hgi hi' hv'' hm'
  obtain ⟨hp,hr,_,he,hk,_,_,hl'⟩ := hi
  obtain ⟨Y,hy,hc⟩ := (hi' (t i) hm' _ _ hr he (hk _ (Nat.div_le_self _ m))).2
  refine ⟨Y,(Finset.coe_subset.mpr hy.1).trans hv'',hy.2,?_⟩
  intro F hF
  have hA := hy.1.trans (outer_room (e i) (Nat.div_le_self _ m))
  have hB := erode_subset (e i) (12*n i)
  exact near (Detect.Row.of_band (t i)).free hA (margin _ hp)
    (Finset.disjoint_left.mpr fun _ hx hy => (Finset.mem_sdiff.mp hx).2 hy)
    hB hc (bounded hF) (hF.2.2.mono (Recovery.Block.Unit.outer he hp hl' hgi))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Block.Fit
