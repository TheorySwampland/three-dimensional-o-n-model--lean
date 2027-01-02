module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Whitney.Sparse.Price

/-! Specialize to the identity kernel to control the absolute sum of the original cylinder coefficients, including observations at the current layer. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Whitney.Transfer

open Critical Reference Finset Filter
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Magnetic.Word.Random (Kernel)
open Magnetic.Word.Trace (Path)
open Magnetic.Word.Survey (Sensed)
open Magnetic.Word.Cluster (rings)
open scoped Classical

variable {A I : Type} [Fintype A] [Fintype I] {m B j n : ℕ}
    {K : Channel (width m) A} {S : Finset Site} {i : ℤ}

open Real (exp)
open PowerSeries
open Meet (PositiveScale window)
open Magnetic.Word.Latent (outcome_nonneg)
open Magnetic.Word.Probe (Reads)

variable [MeasurableSpace A]
    {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {U : ℤ → Reference.Expansion ℕ A X} {s k : ℕ} {x : X}
    {l : Filter ℕ} {w A₀ : ℕ → ℝ} {T : ℕ → ℕ} {z : ℕ → ℤ → Letters A} {ε : ℝ}

theorem direct (hu : Reads (entries (z s i) S) U s i)
    (hp : ∀ y, 0 < entries (z s i) S y) (x : X) (k : ℕ) :
    Toll.moment (z s i) (Route.point (id : (↥S → A) → ↥S → A)) U s i x k 1 =
      ∑ y, |U i S y s k (fun _ => x)| := by
  let F := Route.point (id : (↥S → A) → ↥S → A)
  refine sum_congr rfl fun a _ => ?_
  rw [pow_one,← abs_of_nonneg (outcome_nonneg (z s i) F a),← abs_mul,
    Toll.weighted hu hp,Toll.evaluate_eq]
  simp [F,Route.point,ite_mul]

theorem sparse_absolute [Nonempty A] [MeasurableSingletonClass A]
    (hw : PositiveScale l w) (hT : Meet.Weight.Room l w A₀ T)
    (hu : Trace.Source l T K z U) (hm : 1 ≤ m) (hc : Meet.Mixing.Interior K)
    (B q k : ℕ) (hε : 0 < ε) :
    ∀ᶠ s in l, ∀ i : ℤ, (i.natAbs:ℝ) ≤ B*Meet.window w s →
      ∀ S ⊆ box ⌈exp (B*Meet.window w s)⌉₊, (S.card:ℝ) ≤ Meet.window w s^q →
      ∀ x : X, ‖x‖ ≤ 1 → ∑ y, |U i S y s k (fun _ => x)| ≤ exp (ε*Meet.window w s) := by
  filter_upwards [sparse_price hw hT hu hm hc B q k 1 hε] with s hs i hi S hS hh x hx
  let F := Route.point (id : (↥S → A) → ↥S → A)
  rw [← direct (hu.reads s i S) (hu.positive s i S) x k]
  exact Toll.upper (hu.reads s i S) (hs i hi S hS hh F.mass ⟨F.nonneg,F.one⟩ x hx)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Whitney.Transfer
end
