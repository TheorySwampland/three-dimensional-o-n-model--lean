module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Coordinate.Dual
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Strong.Inverse

/-! Restore the radius of the dual rows across a spectral gap.
The near and center cuts may have different numerical heights. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Coordinate

open Filter Finset MeasureTheory Critical Stress Reference
open Critical.Interaction (Kernel)
open Spherical (Data Hall)
open Network.Flow (radial)
open Stress.Insertion.Radial (Band UnitRadius flow flow_mul flow_symm band_lower)
open Meet.Reading (Hilbert)
open Recovery.Letter (Word)
open scoped Classical Topology RealInnerProductSpace

variable {Q : FieldLaw 2} {K : Kernel 2} {Δ p B b t : ℝ}
    {W : Submodule ℝ (Hall K Δ)}
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]

open Spherical (labels Strong Weak Motion CutsAt)
open Spherical.Forecast (layer)
open Network.Flow.Cut (Combination)
open Stress.Insertion.Radial (band_mono)

variable {I : Type*} {l : Filter I} {P : I → FieldLaw 2} {k : I → Kernel 2}
    {δ : I → ℝ} {p₀ : ℝ}
    {U : ∀ i, Submodule ℝ (Hall (k i) (δ i))}
    [FiniteDimensional ℝ W] [∀ i, FiniteDimensional ℝ (U i)]
    (s : Data Q K Δ) (si : ∀ i, Data (P i) (k i) (δ i))
    (h : Sector W p₀) (h' : ∀ i, Sector (U i) p)

def Gap (l : Filter I) (k : I → Kernel 2) (δ : I → ℝ) (K : Kernel 2) (Δ p : ℝ) : Prop :=
  0 ≤ p ∧ FiniteDimensional ℝ (layer K Δ p) ∧
    (∃ d D, d < p ∧ p < D ∧ layer K Δ p = layer K Δ d ∧ layer K Δ D = layer K Δ p) ∧
      ∃ A : ∀ i, Hall (k i) (δ i) →L[ℝ] Hall (k i) (δ i), CutsAt l p A

theorem restore_row (u : Motion l P k δ Q K Δ) (hg : Gap l k δ K Δ p)
    (hp : p₀ ≤ p) (hB : 1 < B) (x : Combination)
    (hs : Strong l (fun i => (U i).starProjection (labels (k i) (δ i) x))
      (W.starProjection (labels K Δ x))) :
    Strong l (fun i => ((h' i).undo (si i) hB (labels (k i) (δ i) x)).val)
      (h.undo s hB (labels K Δ x)).val := by
  obtain ⟨hp',hf,⟨d,D,hd,hD,ha,hb⟩,A,hA⟩ := hg
  let := hf
  refine Spherical.Strong.restore u hd hD ha hb hp' hA hB
    (band_mono hp (h.low (h.undo s hB _).property))
    (.of_forall fun i => (h' i).low ((h' i).undo (si i) hB _).property) ?_
  simp only [Sector.undo_spec]
  exact hs

variable {j : ℕ} {e : W ≃ₗ[ℝ] (Fin j → ℝ)}
    {ei : ∀ i, U i ≃ₗ[ℝ] (Fin j → ℝ)} {a : Fin j → Combination}
    {v : ∀ i, Hall (k i) (δ i)} {v₀ : Hall K Δ}

theorem read_rows (u : Motion l P k δ Q K Δ) (hg : Gap l k δ K Δ p) (hp : p₀ ≤ p)
    (hB : 1 < B) (ha : Rows e a) (hi : ∀ i, Rows (ei i) a)
    (hs : ∀ t, Strong l (fun i => (U i).starProjection (labels (k i) (δ i) (a t)))
      (W.starProjection (labels K Δ (a t)))) (hv : Weak l v v₀) :
    Tendsto (fun i => ei i ((h' i).undo (si i) hB (v i))) l (𝓝 (e (h.undo s hB v₀))) := by
  apply tendsto_pi_nhds.mpr
  intro t
  rw [ha.undo]
  refine ((restore_row s si h h' u hg hp hB _ (hs t)).test hv).congr fun i => ?_
  exact ((hi i).undo (h' i) (si i) hB (v i) t).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Coordinate
end
