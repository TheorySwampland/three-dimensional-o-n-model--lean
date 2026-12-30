module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Mixed.Sector

/-! The same physical grid carries the analytic leg measurements
and every surrounding observation experiment. The two limits agree
on a cone with all magnetic points in the near half. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Mixed

open Filter MeasureTheory Real Set
open Critical NonGaussian Stress.Fixed Stress.Fixed.Construction
open QFTInfra.Foundation (Point Config)
open Stress.Fixed.Construction.Response (mesh mesh_vanishing mesh_val)
open Thermal.Exclusion.Detection.Mixing (Priced)
open scoped Topology

open Axis.Purity.Insert (Grid Column)
open Peak.Wall (terminal tendsto_terminal)
open Peak.Wall.Width (Reading)
open Selection.Threshold (Fiber)
open Selection.Network.Mobius.Table (monic)
open Thermal.Exclusion.Delete.Exterior (radius_limit)
open Thermal.Exclusion.Detection.Positive.Cross (Frame)
open Thermal.Dose.Transport.Physical (Heats)
open UniqueCFT.Entropy.PulseWord.Algebra (Conjugation)
open UniqueCFT.Geometry.Wedge (Flow Motion)
open QFTInfra.LatticeMaximalCorrelation (shift)
open Radial.Forecast (Planes ofGrid)
open Insertion (axisSite)

variable {u : Ultrafilter ℕ} {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {hν : IsFreeBoundaryState betaChi ν} {t : ℕ → ℝ} {g : Grid hν u t}
    {P : Fiber} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {E : Radial.Forecast.Experiment u P H} {X : ℕ → Observable}
    {v : Point 2} {s : ℝ} {w : ℕ → Site}

structure Aligned (g : Grid hν u t) (X : ℕ → Observable) (E : Radial.Forecast.Experiment u P H) :
    Prop where
  state : E.ν = ν
  mesh : E.N = terminal ∘ t
  central : E.X = X
  law : E.Q = g.Q
  family : ∀ {n : ℕ} (k : Fin n → Fin 2) (z : Config 2 n) (i : ℕ),
    E.family (monic k z) i = X i * g.read g.cell (monic k z) i

theorem aligned_grid {C : Frame P (u : Filter ℕ)} {j : P.E →ₗᵢ[ℝ] H}
    {J : Conjugation H} {l : Flow (Motion H)} {p : ℝ → H →L[ℂ] H}
    {b B : ℝ} {r : ℕ → ℕ} (K : Column g)
    (hN : Tendsto (fun i => (terminal (t i) : ℝ) / exp (t i)) u (𝓝 1))
    (hp : Planes C (terminal ∘ t) j p) (hh : Heats J l p) (hb : 0 < b)
    (hr : Tendsto (fun i => (r i : ℝ) / terminal (t i)) u (𝓝 b))
    (hB : 0 < B) (hx : Priced ↑u r X B) :
    Aligned g X (ofGrid g K hN hp hh hb hr hB hx) :=
  ⟨rfl, rfl, rfl, rfl, fun _ _ _ => rfl⟩

variable [CompleteSpace P.E] [CompleteSpace H]

theorem Table.agree (A : Table u ν t X) (h : Aligned g X E)
    (hP : g.Q ∈ primaryLaws ν g.F g.p) (ht : Current.BoundedTwist)
    (hx : PowerPrice u (terminal ∘ t) X 3) (hX : ∀ᶠ i in u, WallFilter.Scalar (X i))
    (hs : 0 < s) (hv : ‖v‖ < s / 512) (hv₂ : v 2 = 0)
    (hw : Tendsto (fun i => Stress.position (g.a i) (w i)) u (𝓝 v))
    (hw₂ : ∀ᶠ i in u, w i 2 = 0) :
    ∃ y : H, Reading E.C E.N E.j (fun i => shift (w i) (X i)) s y ∧
      ∀ {n : ℕ} (k : Fin n → Fin 2) {z : Config 2 n}, E.Clear s z →
      A.H _ (symbols k) (marked (cone s v) z) = E.mixed s (Sum.inl ∘ k) z y := by
  have hq := radius_limit (tendsto_terminal.comp g.tends) hs
  have hf := position_mesh g hw
  have h₁ : PowerPrice u E.N E.X 3 := by rwa [h.mesh, h.central]
  have h₂ : ∀ᶠ i in u, WallFilter.Scalar (E.X i) := by rwa [h.central]
  rw [← h.mesh] at hq
  have h₃ : Tendsto (fun i => Stress.position (mesh (E.N i)) (w i)) u (𝓝 v) := by
    rw [h.mesh]
    exact hf
  obtain ⟨y, hy, ha⟩ := paired_magnetic E ht hs h₁ h₂ hq h₃ hw₂ hv
  rw [h.central] at hy
  refine ⟨y, hy, fun {_} k {z} hz => ?_⟩
  have hl := ha k hz
  have hΔ := E.scales
  rw [h.law] at hΔ
  simp only [h.state, h.family, h.central, h.mesh, Function.comp_apply] at hl
  exact tendsto_nhds_unique (A.monomial g hP hΔ g.follows_cell (cone_limit g hs hw) k
    (separated hv₂ hz)) hl


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Mixed
end
