module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Transport
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Contact.Piece

/-! A local planar vector can be approximated by limits supported
on finite separated patches of arbitrarily small diameter. A weak
limit stays measurable on every fixed enlargement of its support. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening

open Critical Filter MeasureTheory StatisticalMechanics.PhaseDiagram
open Equator.Plane.Bridge (Config)
open Length (Band)
open Recovery Recovery.Plane
open Recovery.Plane.Transport
open Recovery.Plane.Footprint (planeLift)
open Recovery.Plane.Local (rectangle neighborhood)
open UniqueCFT.Entropy.Kosaki (lpMeas_mono lpMeas_iInf)
open scoped RealInnerProductSpace
open scoped Topology

variable {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ}
    {b : ℕ → Band} {μ : FieldLaw 2} {π : ℕ → Ξ → Config} {G : Ξ → Field 2}
    {S : LatticeFamily} {a z : ℕ → Spacing}
    (r : Surface.Realization ρ b μ π G (fun i => Recovery.Strong.Mesh.field S (fun _ => z i) (a i)))

def pieces
    (V : Set ℂ) (δ : ℝ) : Set (Lp ℝ 2 μ.toMeasure) :=
  {y | ∃ (I : Type) (_ : Finite I) (u v : I → ℂ),
    (∀ i, (u i).re ≤ (v i).re) ∧ (∀ i, (u i).im ≤ (v i).im) ∧
    (Pairwise fun i j => Disjoint (rectangle (u i) (v i)) (rectangle (u j) (v j))) ∧
    (∀ i, rectangle (u i) (v i) ⊆ V) ∧
    (∀ i, Metric.diam (rectangle (u i) (v i)) < δ) ∧
    ∃ (l : Filter ℕ) (_ : l.NeBot) (_ : l ≤ atTop)
       (e : ℕ → ℝ) (A : ℕ → Set Site) (C : ℝ) (f : ℕ → Lp ℝ 2 ρ),
      Tendsto e l (𝓝 0) ∧
      (∀ᶠ n in l, ∀ x ∈ A n, ∃ z ∈ Local.Union.patch u v,
        dist (location (a n) x) (planeLift z) ≤ e n) ∧
      (∀ᶠ n in l, ‖f n‖ ≤ C) ∧
      (∀ᶠ n in l, f n ∈ lpMeas ℝ ℝ ((Cell.information (A n)).comap (π n)) 2 ρ) ∧
      ∀ x : Lp ℝ 2 μ.toMeasure, Tendsto (fun n => ⟪embed r.field x,f n⟫) l (𝓝 ⟪x,y⟫)}

/-- Approximability by limit readings of finite separated families,
with all pieces in one relatively compact subregion. -/
def inside
    (E : Set ℂ) : Set (Lp ℝ 2 μ.toMeasure) :=
  {y | ∃ V, IsOpen V ∧ IsCompact (closure V) ∧ closure V ⊆ E ∧
    ∀ δ > 0, y ∈ closure (pieces r V δ)}

variable [IsProbabilityMeasure ρ] {D : ℕ → ℕ → MeasurableSpace Config} {J : ℕ → MeasurableSpace (Field 2)}
    {ι : Type*} {l : Filter ι} [l.NeBot] {k : ι → ℕ} {A : ι → MeasurableSpace Config}
    {C : ℝ} {f : ι → Lp ℝ 2 ρ} {y : Lp ℝ 2 μ.toMeasure}

theorem localize
    (h : ∀ j, Opening.Transports ρ b μ π G (D j) (J j)) (hj : Antitone J)
    (hk : Tendsto k l atTop) (ha : ∀ j, ∀ᶠ i in l, A i ≤ D j (k i))
    (hb : ∀ᶠ i in l, ‖f i‖ ≤ C)
    (hf : ∀ᶠ i in l, f i ∈ lpMeas ℝ ℝ ((A i).comap (π (k i))) 2 ρ)
    (hw : ∀ x : Lp ℝ 2 μ.toMeasure,
      Tendsto (fun i => ⟪embed r.field x, f i⟫) l (𝓝 ⟪x, y⟫)) :
    y ∈ lpMeas ℝ ℝ (⨅ j, J j) 2 μ.toMeasure := by
  rw [lpMeas_iInf μ.toMeasure (fun j => (h j).limit) hj]
  refine (Submodule.mem_iInf _).mpr fun j => ?_
  refine Recovery.Plane.Contact.weak (P := record μ.toMeasure (h j).limit)
    (Q := fun n => record ρ (pulled_le (r.mesh n) ((h j).le n)))
    (Opening.germ_limit (J := ⟨J j,(h j).limit⟩) r (h j)) hk hb ?_ hw
  filter_upwards [ha j,hf] with i hi hf'
  exact lpMeas_mono ρ (MeasurableSpace.comap_mono hi) hf'

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening
end
