module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Design
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Moment
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Density
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Transit.Point.Grid

/-! Read the same Gaussian cell amounts at any fixed physical
zoom. Testing every moving separated tuple already gives the
uniform neighborhood control needed for the tensor family. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Design

open Critical Filter MeasureTheory StatisticalMechanics PhaseDiagram QFTInfra.Foundation
open Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Mesh
open scoped Topology

local notation "Ω" => SpinConfiguration 2

open Stress (position)
open Forecast (domain prediction)

variable {S : LatticeFamily} {Q : FieldLaw 2} {b : ℕ → Length.Band} {a z : ℕ → Spacing}
    {F : Entries} {D η c C r : ℝ} (d : Design)

def cells (b : ℕ → Length.Band) (a : ℕ → Spacing) : ℕ → Table :=
  fun k => d.amount (b k) (a k)

/-- The mesh of the magnetic windows can be a fixed multiple of
the mesh that selected the Gaussian report. -/
def Limit (S : LatticeFamily) (Q : FieldLaw 2) (F : Entries) : Prop :=
  ∀ (b : ℕ → Length.Band) (a z : ℕ → Spacing) (r : ℝ) (hr : 0 < r),
    Realization S b (zoomMesh r hr ∘ a) z Q →
      ∀ {n : ℕ} (l : Fin n → Fin 2) (y : Config 2 n) (x : Point 2),
      Function.Injective (Fin.cons x y) → ∀ i j, ∀ w : ℕ → Fin n → Site,
      Tendsto (fun k => position (zoomMesh r hr (a k)) ∘ w k) atTop (𝓝 (relative y x)) →
      Tendsto (fun k => entry (b k) (z k)
        (density (zoomMesh r hr ∘ a) (d.cells b a) k i j) l (w k)) atTop (𝓝 (F n l y i j x))

theorem reads (hf : d.Limit S Q F) (hr : 0 < r)
    (h : Realization S b (zoomMesh r hr ∘ a) z Q) :
    Reads b (zoomMesh r hr ∘ a) z (density (zoomMesh r hr ∘ a) (d.cells b a)) F := by
  intro n l y x hi i j ε hε
  by_contra! hbad
  let e (m : ℕ) := 1 / (m + 1 : ℝ)
  have ht : Tendsto e atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hm (m : ℕ) : ∃ k ≥ m, ∃ w : Fin n → Site,
      dist (position (zoomMesh r hr (a k)) ∘ w) (relative y x) < e m ∧
      ε < dist (entry (b k) (z k) (density (zoomMesh r hr ∘ a) (d.cells b a) k i j) l w)
        (F n l y i j x) := by
    obtain ⟨k,hk,hm⟩ := ((hbad (e m) (by unfold e; positivity)).and_eventually
      (eventually_ge_atTop m)).exists
    exact ⟨k,hm,hk⟩
  choose k hk w hw he using hm
  have hk' := tendsto_atTop_mono hk tendsto_id
  have hv : Tendsto (fun m => position (zoomMesh r hr (a (k m))) ∘ w m) atTop
      (𝓝 (relative y x)) :=
    tendsto_iff_dist_tendsto_zero.mpr
      (squeeze_zero (fun _ => dist_nonneg) (fun m => (hw m).le) ht)
  have hlim := hf (b ∘ k) (a ∘ k) (z ∘ k) r hr (Infrared.Transit.Grid.subsequence h hk')
    l y x hi i j w hv
  obtain ⟨m,hm⟩ := (Metric.tendsto_nhds.mp hlim ε hε).exists
  exact (he m).not_ge hm.le

theorem unscaled (hf : d.Limit S Q F) (h : Realization S b a z Q) :
    Reads b a z (density a (d.cells b a)) F := by
  have he : zoomMesh 1 one_pos ∘ a = a := funext fun k => Subtype.ext
    (by simp [zoomMesh,Dilation.mesh])
  have ht : Reads b (zoomMesh 1 one_pos ∘ a) z (density (zoomMesh 1 one_pos ∘ a) (d.cells b a)) F :=
    d.reads (a := a) hf (r := 1) one_pos
      (show Realization S b (zoomMesh 1 one_pos ∘ a) z Q by rw [he]; exact h)
  rwa [he] at ht

def Price (b : ℕ → Length.Band) (a : ℕ → Spacing) (D : ℝ) : Prop :=
  ∀ᶠ k in atTop, ∀ i j,
    lpNorm (Contact.project (b k) (domain (a k)) (d.amount (b k) (a k) i j))
      4 (XY.freeState (b k)).toMeasure ≤ (a k).val^3 * D

theorem forecast (z : ℕ → Spacing) (hd : d.Price b a D) :
    ∀ᶠ k in atTop, ∀ i j,
      (∫ σ, (prediction (b k) (a k) (d.table (b k) (a k) (z k) i j) σ)^2
        ∂(XY.freeState (b k)).toMeasure) ≤ D^2 ∧
      (∫ σ, (prediction (b k) (a k) (d.table (b k) (a k) (z k) i j) σ)^4
        ∂(XY.freeState (b k)).toMeasure) ≤ D^4 :=
  hd.mono fun k hk i j =>
    forecast_bound_lpNorm (b k) (a k) (d.amount_test _ _ i j).continuous (hk i j)

theorem samples (hf : d.Limit S Q F) (h : Realization S b a z Q) (hd : d.Price b a D) :
    Samples b a z (fun k => d.table (b k) (a k) (z k)) F D :=
  ⟨d.unscaled hf h,d.tests b z h.fine,Eventually.of_forall fun _ => d.trace _ _ _,
    (d.forecast z hd).mono fun _ hk i j => (hk i j).1⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Design
end
