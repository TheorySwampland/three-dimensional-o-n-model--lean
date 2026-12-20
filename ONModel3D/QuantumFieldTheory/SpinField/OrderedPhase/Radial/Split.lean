module

public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Radial.Direction
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Radial.Product
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Torus

/-! Single-site angular decomposition in embedding/association/rank.md and
continuity/small.md, lines 25 and 35. The two components of each vector
store one real coordinate for a sign and two for a circle. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase

open Filter MeasureTheory
open scoped Topology InnerProductSpace
open QFTModel.ONModel3D.StatisticalMechanics
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram

namespace Radial

open Critical.AxialComparison
open scoped unitInterval

structure Sector where
  Ω : Type
  [topology : TopologicalSpace Ω]
  [measurable : MeasurableSpace Ω]
  [borel : BorelSpace Ω]
  [compact : CompactSpace Ω]
  [countable : SecondCountableTopology Ω]
  μ : Measure Ω
  [prob : IsProbabilityMeasure μ]
  dir : Ω → ℝ × ℝ
  cont : Continuous dir
  unit : ∀ a, pair (dir a) (dir a) = 1
  good : ∀ {V E : Type} [Fintype V] [Fintype E] (x y : E → V)
    {J : E → ℝ} {h : V → ℝ}, 0 ≤ J → 0 ≤ h → Direction μ dir x y J h

attribute [instance] Sector.topology Sector.measurable Sector.borel Sector.compact
  Sector.countable Sector.prob

abbrev Coords := (ℝ × ℝ) × (ℝ × ℝ)

def assemble (P Q : Sector) (a : I × P.Ω × Q.Ω) : Coords :=
  (Real.sqrt a.1.val • P.dir a.2.1, Real.sqrt (1-a.1.val) • Q.dir a.2.2)

theorem continuous_assemble (P Q : Sector) : Continuous (assemble P Q) :=
  ((continuous_subtypeVal.comp continuous_fst).sqrt.smul
    (P.cont.comp (continuous_fst.comp continuous_snd))).prodMk
      ((continuous_const.sub (continuous_subtypeVal.comp continuous_fst)).sqrt.smul
        (Q.cont.comp (continuous_snd.comp continuous_snd)))

variable {N : ℕ+} {A : Finset (Fin N)} {i j : Fin N}

def proj (A : Finset (Fin N)) (s t : Spin N) := ∑ a ∈ A, s.val a * t.val a

structure Split (A : Finset (Fin N)) (i j : Fin N) where
  P : Sector
  Q : Sector
  prior : Measure I
  [prob : IsProbabilityMeasure prior]
  coord : Spin N → Coords
  cont : Continuous coord
  left : ∀ s t, pair (coord s).1 (coord t).1 = proj A s t
  right : ∀ s t, pair (coord s).2 (coord t).2 = proj Aᶜ s t
  fst : ∀ s, (coord s).1.1 = s.val i
  snd : ∀ s, (coord s).2.1 = s.val j
  law : (sphereLaw N).map coord = (prior.prod (P.μ.prod Q.μ)).map (assemble P Q)

attribute [instance] Split.prob

def sample (P Q : Sector) {V : Type} (u : V → I) (a : V → P.Ω) (b : V → Q.Ω)
    (v : V) : Coords := assemble P Q (u v, a v, b v)

theorem Split.integral (D : Split A i j) {V : Type} [Fintype V] {F : (V → Coords) → ℝ}
    (hf : Continuous F) :
    (∫ s, F (D.coord ∘ s) ∂spinProduct N V) =
      ∫ u, ∫ a, ∫ b, F (sample D.P D.Q u a b) ∂Measure.pi fun _ => D.Q.μ
        ∂Measure.pi fun _ => D.P.μ ∂Measure.pi fun _ => D.prior :=
  integral_product_split V D.cont (continuous_assemble D.P D.Q) hf D.law

end Radial

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase
end
