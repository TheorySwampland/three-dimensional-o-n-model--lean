module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Mixed.Sliding
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Filter.Symmetry

/-! The far scalar reads a translated radial output. The same
common plane and the same eigenvector work for every clean
magnetic configuration in the open sector. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Mixed

open Filter MeasureTheory Real Set
open Critical NonGaussian Stress.Fixed Stress.Fixed.Construction
open QFTInfra.Foundation (Point Config)
open Stress.Fixed.Construction.Response (mesh mesh_vanishing mesh_val)
open Thermal.Exclusion.Detection.Mixing (Priced)
open scoped Topology

open Axis.Purity.Insert (Grid)
open Peak.Wall (terminal)
open Peak.Wall.Width (Reading output)
open Selection.Threshold (Fiber)
open UniqueCFT.Geometry.Wedge (Translation)
open WallFilter.Shift (Sliding)
open QFTInfra.LatticeMaximalCorrelation (shift)

variable {u : Ultrafilter ℕ} {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {hν : IsFreeBoundaryState betaChi ν} {t : ℕ → ℝ} {g : Grid hν u t}
    {P : Fiber} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {E : Radial.Forecast.Experiment u P H} {X : ℕ → Observable}
    {M : Translation H} {x : H} {v : Point 2} {s : ℝ} {n : ℕ} {z : Config 2 n}

structure Scalar (u : Ultrafilter ℕ) (t : ℕ → ℝ) (X : ℕ → Observable) : Prop where
  price : PowerPrice u (terminal ∘ t) X 3
  symmetry : ∀ᶠ i in u, WallFilter.Scalar (X i)

theorem Scalar.bounded (h : Scalar u t X) : ∀ᶠ i in u, IsBoundedObservable (X i) := by
  obtain ⟨_, _, h₁⟩ := h.price
  exact (h₁ 1 one_pos).mono fun _ hi => hi.1

open Peak Peak.Curvature
open Equator.Quiet.Profile.Primitive (Family Control)
open Stress.Fixed.Construction.Mesh

theorem sampled_scalar {Y : ℝ → FieldLaw 2} {F O O' : Set (FieldLaw 2)} {m : FieldLaw 2 → ℝ}
    {b : ℝ → ℝ} {t₀ τ : ℝ} {D : Correction Y F O m b t₀} {q : ℕ → Sample}
    {V : ℝ → Fin 3 → Observable} {A : ℝ → ℝ → ℝ → Observable} {c : Control}
    (h : Family c ν Y O' V b t₀ D.β τ A) (hO : O ⊆ O')
    (hq : ∀ i, Sample.Valid D (q i)) (hd : Tendsto (Sample.depth ∘ q) atTop atTop)
    (hv : Tendsto (Sample.ν ∘ q) atTop (𝓝 0)) (hu : (u : Filter ℕ) ≤ atTop) :
    Scalar u (fun i => (q i).j) (stepReading D q (atVisit A q)) := by
  have hp := visit_primitive h hO hq hd hv
  refine ⟨primitive_price hq hd hv c.rate hp c.cost_pos hu, ?_⟩
  filter_upwards [hp.filter_mono hu] with i hi
  exact hi.scalar.smul _

variable [CompleteSpace P.E] [CompleteSpace H]

theorem Table.orbit (A : Table u ν t X) (h : Aligned g X E)
    (hP : g.Q ∈ primaryLaws ν g.F g.p) (ht : Current.BoundedTwist)
    (hx : Scalar u t X) (hl : Sliding E.C E.N E.j M) (hr : Reading E.C E.N E.j X s x)
    (hv : ‖v‖ < s / 512) (hv₀ : 0 < v 0) (hv₁ : 0 < v 1) (hv₂ : v 2 = 0)
    (k : Fin n → Fin 2) (hz : E.Clear s z) :
    A.H _ (symbols k) (marked (cone s v) z) = E.mixed s (Sum.inl ∘ k) z (translateVector M v x) := by
  rw [h.mesh] at hl hr
  obtain ⟨w, hw, hw₂, hh⟩ := shift_reading g hl hx.bounded hr hv₀ hv₁ hv₂
  rw [← h.mesh] at hh
  obtain ⟨y, hy, he⟩ := A.agree h hP ht hx.price hx.symmetry hz.pos hv hv₂ hw
    (.of_forall hw₂)
  rw [he k hz, hy.unique hh E.planes.top hz.pos]

theorem Table.radial (A : Table u ν t X) (h : Aligned g X E)
    (hP : g.Q ∈ primaryLaws ν g.F g.p) (ht : Current.BoundedTwist)
    (hx : Scalar u t X) (hl : Sliding E.C E.N E.j M) (hr : Label E.C E.N E.j E.J E.l E.p X 3 x)
    (hv : ‖v‖ < s / 512) (hv₀ : 0 < v 0) (hv₁ : 0 < v 1) (hv₂ : v 2 = 0)
    (k : Fin n → Fin 2) (hz : E.Clear s z) :
    A.H _ (symbols k) (marked (cone s v) z) =
      E.mixed s (Sum.inl ∘ k) z
        (translateVector M v (output E.J E.l E.p s ((s ^ 3)⁻¹ • x))) :=
  A.orbit h hP ht hx hl (hr.read _ hz.pos) hv hv₀ hv₁ hv₂ k hz


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Mixed
end
