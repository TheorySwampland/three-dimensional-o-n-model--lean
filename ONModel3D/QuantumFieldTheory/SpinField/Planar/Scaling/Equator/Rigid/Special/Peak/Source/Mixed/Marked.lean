module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Mixed.Plane
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Mixed.Monomial

/-! On magnetic words the auxiliary widths disappear identically.
The common plane reading then computes the mixed function for all
choices of magnetic marks. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Mixed

open Filter MeasureTheory Real Set
open Critical NonGaussian Stress.Fixed Stress.Fixed.Construction
open QFTInfra.Foundation (Point Config)
open Stress.Fixed.Construction.Response (mesh mesh_vanishing mesh_val)
open Thermal.Exclusion.Detection.Mixing (Priced)
open scoped Topology

open QFTInfra.LatticeMaximalCorrelation (shift)
open Selection.Threshold (Fiber)
open Selection.Network.Mobius.Table (monic place push_X)
open Selection.Network.Eliminate.Origin.Cap.Traction (Mark array seed fine)
open Insertion (axisSite)

variable {u : Ultrafilter ℕ} {P : Fiber}
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (E : Radial.Forecast.Experiment u P H) {s : ℝ} {w : ℕ → Site} {v : Point 2} {q : ℕ → ℕ}
    {n : ℕ} {z : Config 2 n}

theorem magnetic_array (e : Fin n → ℝ) (k : Fin n → Fin 2) (z : Config 2 n) :
    array E.Δ E.W e (Sum.inl ∘ k) z = monic k z := by
  simp only [array, monic, Function.comp_apply, seed, place, push_X, map_one, one_mul, zero_add]

theorem ready_monic (hz : E.Clear s z) (k : Fin n → Fin 2) : E.ready s (monic k z) := by
  obtain ⟨_, _, h⟩ := E.test_array hz
  have hy : Tendsto (fun e => (z, e)) (fine n) (𝓝 z ×ˢ fine n) :=
    tendsto_const_nhds.prodMk tendsto_id
  obtain ⟨e, he⟩ := (hy.eventually h).exists
  rw [← magnetic_array E e]
  exact (he _).1

variable [CompleteSpace H] [CompleteSpace P.E]

theorem mixed_monic (hz : E.Clear s z) (k : Fin n → Fin 2) (y : H) :
    E.mixed s (Sum.inl ∘ k) z y = E.test s (monic k z) y :=
  tendsto_nhds_unique (E.limit hz (Sum.inl ∘ k) y)
    (tendsto_const_nhds.congr fun e => by simp only [magnetic_array])

theorem paired_magnetic (ht : Current.BoundedTwist) (hs : 0 < s)
    (hx : PowerPrice u E.N E.X 3) (hX : ∀ᶠ i in u, WallFilter.Scalar (E.X i))
    (hq : Tendsto (fun i => (q i : ℝ) / E.N i) u (𝓝 s))
    (hw : Tendsto (fun i => Stress.position (mesh (E.N i)) (w i)) u (𝓝 v))
    (hw₂ : ∀ᶠ i in u, w i 2 = 0) (hv : ‖v‖ < s / 512) :
    ∃ y : H, Peak.Wall.Width.Reading E.C E.N E.j (fun i => shift (w i) (E.X i)) s y ∧
      ∀ {n : ℕ} (k : Fin n → Fin 2) {z : Config 2 n}, E.Clear s z →
      Tendsto (fun i => Gap.pairing E.ν (E.family (monic k z) i)
        (shift (axisSite (q i) + w i) (E.X i))) u (𝓝 (E.mixed s (Sum.inl ∘ k) z y)) := by
  obtain ⟨y, hy', hy⟩ := paired_test E ht hs hx hX hq hw hw₂ hv
  refine ⟨y, hy', fun {_} k {_} hz => ?_⟩
  rw [mixed_monic E hz k]
  exact hy _ (ready_monic E hz k)


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Mixed
end
