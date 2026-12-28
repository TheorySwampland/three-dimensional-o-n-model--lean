module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Visitor.Place
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Compact.Radii
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Sphere.Grid
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Normal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Word.Transfer.Block

/-!
# Finite packets of moving lattice sources

Observation radii may differ between sources. Combining packets keeps
all radii in their original order and does not assume equal supports.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Visitor

open Critical
open Critical.Interaction hiding radius
open QFTInfra.Foundation
open QFTInfra.CFT hiding special
open Insertion.Radial Filter MeasureTheory
open scoped Topology ContDiff

open NonGaussian Scaling Construction
open Construction.Response (mesh mesh_val mesh_vanishing)
open QFTInfra.Field.CorrelationFunction
open Sphere (PlaneWord)
open scoped Classical

variable {m d : ℕ} {n : ℕ → ℕ} {y : Config 2 m} {r M : Fin m → ℝ}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {C : ℝ}

structure Packet (n : ℕ → ℕ) (y : Config 2 m) (r M : Fin m → ℝ) where
  x : ℕ → Fin m → Site
  q : ℕ → Fin m → ℕ
  X : ℕ → Fin m → Observable
  place : Tendsto (fun j => position (mesh (n j)) ∘ x j) atTop (𝓝 y)
  rad : ∀ i, Tendsto (fun j => (mesh (n j)).val * (q j i : ℝ)) atTop (𝓝 (r i))
  bounded : ∀ᶠ j in atTop, ∀ i, IsBoundedObservable (X j i)
  support : ∀ᶠ j in atTop, ∀ i, DependsOn (X j i) (box (q j i) : Set Site)
  cost : ∀ᶠ j in atTop, ∀ i, prediction (X j i) (q j i) ≤ M i

namespace Packet

def value (P : Packet n y r M) (j : ℕ) : Observable :=
  Transfer.group (P.X j) (P.x j) Finset.univ

theorem value_apply (P : Packet n y r M) (j : ℕ) (σ : SpinConfiguration 2) :
    P.value j σ = ∏ i, P.X j i (QFTInfra.LatticeMaximalCorrelation.translate (P.x j i) σ) := rfl


def append {y' : Config 2 d} {r' M' : Fin d → ℝ} (P : Packet n y r M)
    (Q : Packet n y' r' M') :
    Packet n (Fin.append y y') (Fin.append r r') (Fin.append M M') where
  x j := Fin.append (P.x j) (Q.x j)
  q j := Fin.append (P.q j) (Q.q j)
  X j := Fin.append (P.X j) (Q.X j)
  place := by
    refine tendsto_pi_nhds.mpr fun i => ?_
    cases i using Fin.addCases with
    | left i =>
      simpa only [Function.comp_apply, Fin.append_left] using tendsto_pi_nhds.mp P.place i
    | right i =>
      simpa only [Function.comp_apply, Fin.append_right] using tendsto_pi_nhds.mp Q.place i
  rad := by
    intro i
    cases i using Fin.addCases with
    | left i => simpa only [Fin.append_left] using P.rad i
    | right i => simpa only [Fin.append_right] using Q.rad i
  bounded := by
    filter_upwards [P.bounded,Q.bounded] with j hP hQ i
    cases i using Fin.addCases with
    | left i => simpa only [Fin.append_left] using hP i
    | right i => simpa only [Fin.append_right] using hQ i
  support := by
    filter_upwards [P.support,Q.support] with j hP hQ i
    cases i using Fin.addCases with
    | left i => simpa only [Fin.append_left] using hP i
    | right i => simpa only [Fin.append_right] using hQ i
  cost := by
    filter_upwards [P.cost,Q.cost] with j hP hQ i
    cases i using Fin.addCases with
    | left i => simpa only [Fin.append_left] using hP i
    | right i => simpa only [Fin.append_right] using hQ i

theorem value_append {y' : Config 2 d} {r' M' : Fin d → ℝ} (P : Packet n y r M)
    (Q : Packet n y' r' M') (j : ℕ) (σ : SpinConfiguration 2) :
    (P.append Q).value j σ = P.value j σ * Q.value j σ := by
  simp only [value_apply, append, Fin.prod_univ_add, Fin.append_left, Fin.append_right]

theorem bound (P : Packet n y r M) (hc : Compact.ProductControl ν C) (hC : 0 < C)
    (hn : Tendsto n atTop atTop) (hr : ∀ i, 0 < r i) (hd : Apart y r) :
    ∀ᶠ j in atTop, |∫ σ, P.value j σ ∂ν.toMeasure| ≤ C^m * ∏ i, M i := by
  have ha : Vanishing (mesh ∘ n) := mesh_vanishing.comp hn
  exact hc.eventually hC ha hr hd P.place P.rad P.bounded P.support P.cost

theorem pairing_bound {y' : Config 2 d} {r' M' : Fin d → ℝ} (P : Packet n y r M)
    (Q : Packet n y' r' M') (hc : Compact.ProductControl ν C) (hC : 0 < C)
    (hn : Tendsto n atTop atTop) (hr : ∀ i, 0 < Fin.append r r' i)
    (hd : Apart (Fin.append y y') (Fin.append r r')) :
    ∀ᶠ j in atTop, |pairing ν (P.value j) (Q.value j)| ≤
        C^(m+d) * ((∏ i, M i) * ∏ i, M' i) := by
  filter_upwards [(P.append Q).bound hc hC hn hr hd] with j hj
  simpa only [pairing, value_append, Fin.prod_univ_add, Fin.append_left, Fin.append_right] using hj

end Packet

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Visitor
end
