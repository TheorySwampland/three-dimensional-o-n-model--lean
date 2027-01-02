module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Reconcile.Rebase.Short
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Reconcile.Rebase.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Reconcile.Rebase.Price

/-! A single scalar comparison transports all the sites of a fixed word. Only coefficients through the requested degree enter from the overlapping visits. -/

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

variable {A : Type} [Fintype A] {lab : Fin 2 → A → ℝ}
    {U : ℤ → Expansion ℕ A X} {w v : List Signal.Mark} {S V : Finset Site}
    {E H : ℝ}

theorem norm_eq {a b : Direction} (h : ∀ i ≤ k, coeff i a = coeff i b) :
    testNorm k 1 a = testNorm k 1 b := by
  rw [testNorm,radius_eq,radius_eq]
  exact sum_congr rfl fun i hi => by rw [h i (mem_range_succ_iff.mp hi)]

def Common (U : ℤ → Expansion ℕ A X) (s j s' l k : ℕ)
    (T : FormalMultilinearSeries ℝ X X) : Prop :=
  ∀ (lab : Fin 2 → A → ℝ) (v : List Signal.Mark) (V : Finset Site)
    (h : ∀ i : Index v, (v.get i).1 ∈ V) (x : X), ∀ i ≤ k,
      coeff i (replace T (direct lab U s' l v h) x) =
        coeff i (direct lab U s j v h x)

theorem direct_bound (hc : Common U s j s' l k T) (hx : ‖x‖ ≤ 1) (hE : 0 ≤ E+H)
    {h : ∀ i : Index w, (w.get i).1 ∈ S} {h' : ∀ i : Index v, (v.get i).1 ∈ V}
    (hp : ∀ y, ‖y‖ ≤ 1 → testNorm k 1 (p s' l w y - direct lab U s' l w h y) ≤ E)
    (hm : ∀ y, ‖y‖ ≤ 1 → testNorm k 1
      (direct lab U s' l w h y - direct lab U s' l v h' y) ≤ H) :
    testNorm k 1 (replace T (p s' l w) x - direct lab U s j v h' x) ≤ price T k * (E+H) := by
  have he : testNorm k 1 (replace T (p s' l w) x - direct lab U s j v h' x) =
      testNorm k 1 (replace T (p s' l w) x - replace T (direct lab U s' l v h') x) := by
    refine norm_eq fun i hi => ?_
    rw [map_sub,map_sub,hc lab v V h' x i hi]
  rw [he]
  exact Rebase.difference T hE (fun y hy => (WordJet.Refine.triangle ..).trans
    (add_le_add (hp y hy) (hm y hy))) hx

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Substitution
end
