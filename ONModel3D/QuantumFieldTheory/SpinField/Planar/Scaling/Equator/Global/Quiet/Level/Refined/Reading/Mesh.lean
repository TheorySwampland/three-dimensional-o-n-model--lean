module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Reading.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Reading.Ordinary
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cell.Spacing
import Mathlib.Tactic.Linarith

/-! A finite mesh for one latitude. The only estimates used in
constructing the primitive are finiteness of the separated atom
charges. The same primitive then works for every tested pair. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Reading

open Set Metric
open UniqueCFT.Entropy.PulseWord.Algebra
open scoped Topology

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : Set ℂ → VonNeumannAlgebra H} {A B E F : Set ℂ} {z : ℂ} {r : ℝ}
    {ι : Type*}

variable [DecidableEq ι] [Fintype ι] {D : ι → Set ℂ} {T : Finset ι}

open Refined.Cell Refined.Parity
open Refined.Valuation (Grid observed four)

open Physical (core hull arc)

variable {x Ω : H} {κ a : ℝ} {f : Finset (Finset ι) → ℝ}

structure Mesh (M : Set ℂ → VonNeumannAlgebra H) (x Ω : H) (κ a : ℝ)
    (D : ι → Set ℂ) (f : Finset (Finset ι) → ℝ) : Prop where
  chart : Cell.Chart M (envelope κ) D
  ratio : κ ∈ Ioo (1:ℝ) 2
  step : 0 < a
  small : 24*a ≤ 1
  fine : Fine (tile (envelope κ) D) (a/8)
  tested : Tested (algebra M (envelope κ) D) x Ω (Cell.wide κ a D) f
  ordinary : Ordinary M x Ω κ

def value (M : Set ℂ → VonNeumannAlgebra H) (x Ω : H) (κ a : ℝ)
    (D : ι → Set ℂ) (f : Finset (Finset ι) → ℝ) :=
  onRegion M (envelope κ) D x Ω (sheets κ a D) f

def FiniteAtoms (M : Set ℂ → VonNeumannAlgebra H) (x : H) (κ a : ℝ) (D : ι → Set ℂ) :=
  Valuation.Finite (Cell.apart (tile (envelope κ) D) (a/8)) (fun _ => True)
    (algebra M (envelope κ) D) x

variable [TopologicalSpace.SeparableSpace H]

theorem exists_mesh (c : Cell.Chart M (envelope κ) D) (hκ : κ ∈ Ioo (1:ℝ) 2)
    (ha : 0 < a) (hs : 24*a ≤ 1) (h : Fine (tile (envelope κ) D) (a/8))
    (hm : Parity.Bounded (algebra M (envelope κ) D) Ω) (hx : ‖x‖ = 1) (ho : Ordinary M x Ω κ)
    (hu : FiniteAtoms M x κ a D) (hv : FiniteAtoms M Ω κ a D) :
    ∃ f, Mesh M x Ω κ a D f := by
  obtain ⟨f,hf⟩ := exists_tested hm (h.separation (by linarith only [ha])) hx hu hv
  exact ⟨f,c,hκ,ha,hs,h,hf,ho⟩

namespace Mesh

variable (m : Mesh M x Ω κ a D f)
include m

theorem corner (d : Resolves (envelope κ) D E) (e : Resolves (envelope κ) D F)
    (h : Crossed E F) (hc : ClosedPair M (envelope κ) E F)
    (hi : E ∪ F ⊆ hull κ) (hg : Cell.gap E F (16*a)) :
    let u := value M x Ω κ a D f
    Form.corner M E F x Ω = u E + u F - u (E ∩ F) - u (E ∪ F) :=
  cross m.chart m.tested d e h hc
    (m.ordinary.chart.mono m.chart.net m.tested.unit m.tested.base.vacuum.unit hi)
    (Cell.far m.ratio m.step m.fine (e.sdiff d) (d.sdiff e)
      (fun z hz w hw => (hg w hw z hz).trans_eq (dist_comm ..)))

theorem joint (d : Resolves (envelope κ) D E) (e : Resolves (envelope κ) D F)
    (h : Disjoint E F) (hi : E ∪ F ⊆ hull κ)
    (he : InteriorExact M (envelope κ) E) (hf : InteriorExact M (envelope κ) F)
    (hu : InteriorExact M (envelope κ) (E ∪ F))
    (hx : FiniteInfo x (M E) (M F)) (hΩ : FiniteInfo Ω (M E) (M F))
    (hg : ∀ z ∈ E, ∀ w ∈ F, 16*a < dist z w) :
    let u := value M x Ω κ a D f
    Form.joint (M E) (M F) x Ω - mutualInfo Ω (M E) (M F) = u E + u F - u (E ∪ F) :=
  pair m.chart m.tested d e h he hf hu
    (m.ordinary.chart.mono m.chart.net m.tested.unit m.tested.base.vacuum.unit hi)
    hx hΩ (Cell.far m.ratio m.step m.fine d e hg)

theorem caps (d : Resolves (envelope κ) D (core κ)) (e : Resolves (envelope κ) D (hull κ))
    (hc : Caps M κ) :
    let u := value M x Ω κ a D f
    Form.exterior (M (core κ)) (M (hull κ)) x Ω - Physical.ring Ω M κ =
      u (core κ) + u (hull κ) - u (Cell.shell κ) :=
  cap_ring m.ratio m.chart m.tested d e hc m.ordinary.chart m.ordinary.ring
    m.ordinary.ring_vacuum (far_ring m.ratio m.step m.small m.fine d e)

end Mesh

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Reading
