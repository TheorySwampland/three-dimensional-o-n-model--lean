module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Reconcile.Substitution.Direct
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Reconcile.Substitution.Order
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Reconcile.Terminal.Direct

/-! Restrict the source and translation estimates to the concrete rounded list. The chart's own marks may use a different common origin. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Substitution

open Critical Reference Network Finset WordJet PowerSeries
open Flow.Mark (Book Leg)
open Contact (Words probe marks)
open Magnetic.Word.Geometry (Ready scene)
open Lag (replace)
open Rebase (probeAt direct price)
open Survey (Index)
open Real (exp)
open scoped Classical

variable {X κ : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    {F : Flow.Frame κ} {b : Book κ} {t : F.Tone} {u : Words t}
    {s j s' l k : ℕ} {ε : ℝ}
    {p : ℕ → ℕ → List Signal.Mark → X → Direction}
    {T : FormalMultilinearSeries ℝ X X} {x : X}

open Stress.Fixed.Construction.Mesh.Root.Block (width)
open TreeJet (Baseline table StableLaw)
open Relay.Layout (Readout domain)
open Absolute (list labels)

variable [Fintype κ] {A : Type} [Fintype A]
    {lab : Fin 2 → A → ℝ} {U : ℤ → Expansion ℕ A X}
    {m N B n P D : ℕ} {K : Channel (width m) A}
    {R ρ r : Spacing} {E H Z A₂ C σ δ : ℝ}
    {h : Relay.Layout.Context K N j B n 0 R ρ F b ε r}
    {f : ℕ → Readout A Direction m N j ρ}

def Controls (m k P : ℕ) (lab : Fin 2 → A → ℝ) (U : ℤ → Expansion ℕ A X)
    (p : ℕ → ℕ → List Signal.Mark → X → Direction)
    (s' l : ℕ) (b : Book κ) (t : F.Tone) (ε E Z : ℝ) : Prop :=
  ∀ u, Ready ε t l u → u.card ≤ P →
    let w := marks b t l u
    let v := list b t l u
    ∀ S : Finset Site, ∀ hw : ∀ i : Index w, (w.get i).1 ∈ S,
      (∀ y, ‖y‖ ≤ 1 → testNorm k 1 (p s' l w y - direct lab U s' l w hw y) ≤ E) ∧
      ((∀ i : Index v, ‖(v.get i).1‖ ≤ 12*(width m:ℝ)^(2*l+1)) →
        ∀ V : Finset Site, ∀ hv : ∀ i : Index v, (v.get i).1 ∈ V,
          ∀ y, ‖y‖ ≤ 1 → testNorm k 1
            (direct lab U s' l w hw y - direct lab U s' l v hv y) ≤ Z)

theorem Controls.bound (hc : Controls m k P lab U p s' l b t ε E Z)
    (hp : Common U s j s' l k T) (hEZ : 0 ≤ E+Z)
    (h : Relay.Layout.Context K N j B n 0 R ρ F b ε r)
    (hu : Ready ε t l u) (hP : u.card ≤ P) (hx : ‖x‖ ≤ 1)
    (hv : ∀ i ≤ n, (B:ℝ)^i*r.val ≤ (width m:ℝ)^j) (hj : j ≤ 2*l)
    {a : Index (list b t l u) → Location.Index b n} (ha : Absolute.Realizes b r t l u a) :
    testNorm k 1 (probeAt b p s' l t T x u - direct lab U s j (list b t l u) (ha.domain h) x)
      ≤ price T k * (E+Z) := by
  let v := marks b t l u
  let S := univ.image fun i : Index v => (v.get i).1
  have hw : ∀ i : Index v, (v.get i).1 ∈ S := fun i => mem_image_of_mem _ (mem_univ i)
  obtain ⟨h₁,h₂⟩ := hc u hu hP S hw
  exact direct_bound hp hx hEZ h₁ (h₂ (ha.bound h hv hj) _ (ha.domain h))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Substitution
end
