module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Congruence.Bundle
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Slice.Value

/-! At intermediate orientations choose any valid phase. Recording
its existence prevents composition through an empty family of meshes. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Congruence

open Loop.Time
open Set Metric Filter MeasureTheory
open Loop.Ratio (radius)
open Refined.Latitude (belt widths)
open Refined.Cell (envelope)
open UniqueCFT.Modular.Inclusion (Ground)

variable {θ r : ℝ} {φ : ℂ → ℂ} {f : Aim → Aim} {p q : Aim} {i : Bool}
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {x : H} {τ : ℕ → ℝ} {V : Filter Light.Index}
    {E F A : Set ℂ} {z : ℝ × ℝ} {t : ℝ × ℝ → ℝ}

def Usable (z : ℝ × ℝ) (E : Set ℂ) : Prop :=
  ∃ d ∈ Ioo (1:ℝ) 2, Cap.Select.Aligned (radius z) d E

def Equivalent (G : Ground H) (x : H) (z : ℝ × ℝ) (E F : Set ℂ) : Prop :=
  E = F ∨ Usable z E ∧ Usable z F ∧ Equal G x z E F

theorem usable (hz : z ∈ Loop.patch) (he : Transverse.Circles (frontier E)) : Usable z E := by
  have hu := Transverse.Circles.ball 0 (Cell.chart_pos (ratio_mem hz))
  obtain ⟨d,hd,h⟩ := Dyadic.initial hu (countable_singleton E)
    (fun _ h => (mem_singleton_iff.mp h).symm ▸ he)
  exact ⟨d,hd,h E (mem_singleton _)⟩

namespace Equivalent

theorem symm (h : Equivalent G x z E F) : Equivalent G x z F E := by
  rcases h with he|⟨hu,hv,hh⟩
  · exact .inl he.symm
  exact .inr ⟨hv,hu,fun _ hd _ hd' he he' => (hh _ hd' _ hd he' he).symm⟩

theorem trans (h : Equivalent G x z E A) (g : Equivalent G x z A F) :
    Equivalent G x z E F := by
  rcases h with rfl|⟨hu,⟨d,hd,hv⟩,hh⟩
  · exact g
  rcases g with rfl|⟨_,hw,hk⟩
  · exact .inr ⟨hu,⟨d,hd,hv⟩,hh⟩
  exact .inr ⟨hu,hw,fun _ hl _ hr he hf => (hh _ hl _ hd he hv).trans (hk _ hd _ hr hv hf)⟩

theorem entropy (h : Equivalent G x z E F) (hc : Dyadic.Choices G x t) (hz : z ∈ Loop.patch)
    (he : Cap.Select.Aligned (radius z) (t z) E) (hf : Cap.Select.Aligned (radius z) (t z) F) :
    Slice.entropy G x t z E = Slice.entropy G x t z F := by
  rcases h with rfl|⟨_,_,h⟩
  · rfl
  exact h _ (hc z hz).1 _ (hc z hz).1 he hf

end Equivalent

theorem Bundle.step [TopologicalSpace.SeparableSpace H] (h : Bundle G x τ V) (i : Bool) (ht : θ ∈ belt)
    (hp : p.Safe) (hq : q.Safe) (hp' : (f p).Safe) (hq' : (f q).Safe) (m : Move G x θ φ f) :
    ∀ᵐ r : ℝ, r ∈ widths → Equivalent G x (θ,r) (combine i p q θ r) (combine i (f p) (f q) θ r) := by
  filter_upwards [h.move i ht hp hq hp' hq' m] with r he hr
  have hz : (θ,r) ∈ Loop.patch := ⟨ht,hr⟩
  exact .inr ⟨usable hz (geometry i hp hq ht hr).2.2,
    usable hz (geometry i hp' hq' ht hr).2.2,he hr⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Congruence
