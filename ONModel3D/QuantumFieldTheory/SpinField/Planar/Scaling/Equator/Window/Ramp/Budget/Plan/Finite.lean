module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Avoidance
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Height
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Centered
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Shell.Design
import Mathlib.Tactic.Linarith

/-! The grid in a finite free volume with an old white panel.
The candidate-site cost and the event bound refer to the same
unconditional plan. The new height is selected after fixing the old
labels, independently of the sample used for comparison. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Grid

open Finset StatisticalMechanics MeasureTheory Shell
open NonGaussian (boxSum)
open scoped ENNReal

variable {ν : Scale.State} {n B : ℕ} {M δ m N : ℝ} (g : Problem n M δ m B)
    (t : Grid ν g.R N) (G : Gap g.y g.R ∅) (k : ℕ) (u : Fin n → ℝ)

def finiteTail (C α : ℝ) : Prop :=
  ∀ e : Set White.Sample,
    (∫ q in e, max (Centered.increment g.μ (boxSum ν B) g.W g.J G.P (t.W G g.J)
      (g.panel k u) q) 0 ∂White.law g.μ (boxSum ν B)) ≤
      (4 * (C * N^α) + 15) * Real.sqrt ((White.law g.μ (boxSum ν B)).real e)

def finiteEstimate (C α : ℝ) : Prop :=
  t.finiteTail g G k u C α →
    t.average (t.U G g.J) (t.W G g.J) (Auxiliary.gain g.μ (boxSum ν B) g.W (g.seen k u) G) ≤
      ENNReal.ofReal (C / (N^α)^2 *
        (1 + Auxiliary.price g.μ (boxSum ν B) g.W (g.seen k u) G (t.W G g.J)) / 2)

theorem auxiliary {d : Rate} (hb : 0 < B) (hn : 2 ≤ N)
    (hw : 1/G.width ≤ N^t.β)
    (hp : Auxiliary.price g.μ (boxSum ν B) g.W (g.seen k u) G (t.W G g.J) ≤ d.C * N^d.α)
    (he : t.finiteTail g G k u d.C d.α) (hs : t.finiteEstimate g G k u d.C d.α) :
    ∃ p : Auxiliary.Plan g.μ (boxSum ν B) g.W (g.seen k u) G d N (t.Ω (t.U G g.J)),
      p.ρ = t.law (t.U G g.J) ∧ p.A = t.A (t.U G g.J) := by
  let F := Auxiliary.gain g.μ (boxSum ν B) g.W (g.seen k u) G
  let z := d.C / (N^d.α)^2 *
    (1 + Auxiliary.price g.μ (boxSum ν B) g.W (g.seen k u) G (t.W G g.J))
  have hm := Shell.submodular (g.resamples hb) (boxSum ν B)
  have hz : 0 < z := by
    have h : 0 ≤ Auxiliary.price g.μ (boxSum ν B) g.W (g.seen k u) G (t.W G g.J) :=
      hm.cmi_nonneg_of_disjoint (truth_disjoint (G.middle_inner.mono_right Geometry.region_middle))
    have := d.constant
    unfold z
    positivity
  obtain ⟨Y,hY,hy⟩ := t.select d.degree hn F (fun _ ω =>
    hm.cmi_nonneg_of_disjoint (truth_disjoint (G.middle_inner.mono_right
      ((t.chosen G hw ω).trans Geometry.region_middle)))) hz (hs he)
  exact ⟨⟨_,_,fun _ => Y,_,Geometry.region_middle,fun _ => hY,t.chosen G hw,
    hp,Integrable.of_finite,hy⟩,rfl,rfl⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Grid
end
