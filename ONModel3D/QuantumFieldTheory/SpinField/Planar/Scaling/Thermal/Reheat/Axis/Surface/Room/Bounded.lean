module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Room.Sample
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Matrix.Exterior
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Room.Bounded
import Mathlib.Tactic.Linarith

/-! Lower and upper comparisons on the same mesh pay for a bounded
exterior partner with a strict margin. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Room

open Set Real Filter MeasureTheory Metric
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep PulseWord.Algebra
open UniqueCFT.Geometry.Pulse (above rectangle open_rectangle bounded_rectangle)
open UniqueCFT.Geometry.Wedge (Net)
open UniqueCFT.Entropy.Pulse (planeNet)
open Equator.Arm.Slot.Step.Jump
open Equator.Loop.Time
open Lower.Contact (test)
open scoped ENNReal Pointwise Topology

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {Ω : H} {N : Net H} {M : Set ℂ → VonNeumannAlgebra H}
  {t : ℕ → ℝ} {U : Ultrafilter ℕ} {V : Filter Light.Index} [V.NeBot]
  {b : ℕ → Length.Band} {W D w h K : ℝ} {X Y B C : Set ℂ}

open Lower.Room (collar)

theorem bounded (hprice : Price b t U) (hV : V ≤ Light.mesh U) (hΩ : ‖Ω‖ = 1) (hm : PlanarLocal M)
    (hp : Pairs b Ω M t V) (he : Enlargement b Ω M t V)
    (hw : w ≤ W) (hh : h ≤ D)
    (hk : Fee b t U W D w h K)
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
  obtain ⟨ω,hω,hk'⟩ := select hw hh hk hδ
  have h₁ := (hp ω hω hx hX hb hB hgap).lower (Patch.positive b _ _)
    (Patch.normalized b _ _) (hp.finite hV hprice hΩ hx hX hb hB hgap) (sub_lt_self _ hδ)
  have h₂ := he.upper hp hV hprice hΩ hω hX (Flat.window_bottom ..)
    hy hY hF hF' hxy hcf hsep (hhi.trans_lt (lt_add_of_pos_right _ hδ))
  obtain ⟨p,hu,hv,hs⟩ := (h₁.and (h₂.and ((hk' hX hi hB hd).filter_mono hV))).exists
  change mutualInfo Ω (M X) (M B) - δ < Patch.cost b (test t ω X) (test t ω B) p at hu
  unfold δ at hu hv hs
  linarith only [hn,hu,hv,hs]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Room
end
