module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup.Factor
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup.Approximation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Region
import Mathlib.Tactic.Linarith

/-! Both the interaction margin and the Fourier expansion use a single
strict subcell fixed before the lattice width. Resampling retains the
original positive lower bound on every output letter. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup.Symmetry

open Critical MeasureTheory Filter
open Recovery.Letter Recovery.Layer.Match Recovery.Letter.Restart
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open Selection.Letter.Packet.Field (Margin)
open Selection.Letter.Period.Magnetic (Expansion)
open UniqueCFT.Report (Law)
open scoped Classical

variable {A J : Type} [Fintype A] {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {q r : ℕ} {f : Piece.Row q r → RealTest} {R : Tag.Vector (Piece.Row q r) → Law A}
    {ψ : RealTest} {e : Tag.Gain} {ε d L H ξ freq t : ℝ} {g : J → RealTest}

private theorem margin_of_support {b a : ℝ} (ha : b < a)
    (hs : ∀ k x, b < ‖x‖ → Stair.bundle (Tag.menu ψ f) g k x = 0) :
    ∀ᶠ m : ℕ in atTop, ∀ z (D : (Tag.Slot (Piece.Row q r) J → ℝ) → Law (A × Tag.Bits)),
      Margin (Lookup.channel ψ f g m z D) a := by
  have hw : Tendsto (fun m => (width m:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_atTop_mono
      (fun m => show m ≤ width m by unfold width; omega) tendsto_id)
  filter_upwards [hw.eventually_ge_atTop ((1/2)/(a-b))] with m hm z D
  have hv := (div_le_iff₀ (sub_pos.mpr ha)).mp hm
  intro w y hwy
  dsimp only [Lookup.channel] at hwy ⊢
  unfold Lookup.update Draw.step Draw.signals Draw.reading Draw.sample
  refine congrArg _ (funext fun k => Finset.sum_congr rfl fun x _ => ?_)
  by_cases hx : x.val = 0
  · simp only [Mask.coefficient,Mask.weight,hx,ite_true,zero_mul]
  by_cases he : ‖x.val‖ + 1/2 ≤ (width m:ℝ)*a
  · simp only [Meet.Restart.Tagged.Omit.pad,dite_eq_right hx]
    rw [hwy ⟨x.val,Finset.mem_erase.mpr ⟨hx,x.property⟩⟩ he]
  have ht : b < ‖Stair.point m x.val‖ := by
    rw [Stair.norm_point,lt_div_iff₀ (Nat.cast_pos.mpr (width_pos _))]
    linarith only [hv,he]
  simp only [Mask.coefficient,Mask.weight,ite_eq_right hx,Stair.coefficient,Stair.stencil,
    hs k _ ht,zero_div,zero_mul]

theorem margin [MeasurableSpace A] {μ : FieldLaw 2} (h : Tag.Fits ν ε f R e d)
    (hψ : Pack.Probe μ ψ) (hg : ∀ j x, 3/8 < ‖x‖ → g j x = 0) :
    ∃ a : ℝ, 0 < a ∧ a < 1/2 ∧ ∀ᶠ m : ℕ in atTop,
      ∀ z (D : (Tag.Slot (Piece.Row q r) J → ℝ) → Law (A × Tag.Bits)),
        Margin (Lookup.channel ψ f g m z D) a := by
  obtain ⟨b,hb,hs⟩ := Lookup.support h hψ.margin hg
  obtain ⟨a,ha,ha'⟩ := exists_between hb.2
  exact ⟨a,hb.1.trans ha,ha',margin_of_support ha hs⟩

variable [Fintype J] {D : (Tag.Slot (Piece.Row q r) J → ℝ) → Law (A × Tag.Bits)}

private theorem preserves_lower {I : Type} [Fintype I] {κ : ℝ}
    {F U : (Tag.Slot I J → ℝ) → Law (A × Tag.Bits)}
    (hU : Approximation F L H ξ U) (h : ∀ x a, κ ≤ (F x).mass a) :
    ∀ x a, κ ≤ (U x).mass a := by
  obtain ⟨k,_,s,_,rfl⟩ := hU.sampled
  exact Normalize.Coin.lower h k s

theorem uniform (hD : Approximation (Normalize.table J t (Tag.channel e R freq)) L H ξ D)
    (ψ : RealTest) (f : Piece.Row q r → RealTest) (g : J → RealTest) :
    ∃ κ > (0:ℝ), ∀ m z w a, κ ≤ ((Lookup.channel ψ f g m z D).rule w).mass a := by
  obtain ⟨κ,hκ,h⟩ := Tag.channel_lower e R freq
  have hl := preserves_lower (κ := κ) hD (fun _ a => h _ a)
  exact ⟨κ,hκ,fun _ _ _ => hl _⟩

theorem data [MeasurableSpace A] {μ : FieldLaw 2} (h : Tag.Fits ν ε f R e d)
    (hψ : Pack.Probe μ ψ) (hg : ∀ j x, 3/8 < ‖x‖ → g j x = 0)
    (hD : Approximation (Normalize.table J t (Tag.channel e R freq)) L H ξ D) :
    ∃ u ∈ Set.Ioo (0:ℝ) (1/2), ∃ C > (0:ℝ), ∃ κ > (0:ℝ), ∀ᶠ m : ℕ in atTop, ∀ Δ : ℝ,
      let K := Lookup.channel ψ f g m ((width m:ℝ)^Δ) D
      Margin K u ∧ Expansion K Tag.mark Δ C u ∧ ∀ w a, κ ≤ (K.rule w).mass a := by
  obtain ⟨b,hb,hs⟩ := Lookup.support h hψ.margin hg
  obtain ⟨u,hu,hu'⟩ := exists_between hb.2
  obtain ⟨C,hC,hc⟩ := Lookup.expansion (u := u) (ψ := ψ) (f := f) (g := g) hD.trig
    (fun k x hx => hs k x (hu.trans hx))
  obtain ⟨κ,hκ,hk⟩ := uniform hD ψ f g
  refine ⟨u,⟨hb.1.trans hu,hu'⟩,C,hC,κ,hκ,?_⟩
  filter_upwards [margin_of_support (A := A) hu hs] with m hm Δ
  exact ⟨hm _ D,hc m Δ,hk m _⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup.Symmetry
