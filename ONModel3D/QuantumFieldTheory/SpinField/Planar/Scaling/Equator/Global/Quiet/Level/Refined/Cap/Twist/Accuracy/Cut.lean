module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Stabilizer.Swap.Result
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Observer.Family

/-! The complex measurement from any pair of cuts gives the same amplitude. This lets the collar shrink with the Gaussian time cutoff even though the limiting family was fixed beforehand. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Accuracy

open Critical Critical.Interaction Filter Set Metric MeasureTheory
open NonGaussian (betaChi)
open Planar.Recovery.Plane (space)
open UniqueCFT.Modular.Inclusion (Ground)
open UniqueCFT.Entropy.Pulse (planeNet)
open Scalar (Test generated generators)
open Fast (vector)
open Loop.Ratio (radius)
open Refined.Dyadic (step)
open Cap.Window (innerForm outerForm)
open scoped Topology InnerProductSpace

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {x : H} {ν : Collision.State} {S : LatticeFamily} {p : RealTest}
    {Q : FieldLaw 2} {j : space Q →ₗᵢ[ℂ] H} {c Δ t T b δ i o δ' i₀ o₀ : ℝ}
    {p₁ : ℝ × ℝ} {w : ℂ} {e : Scalar.Law Q c Δ}
    {hΔ : Δ ∈ Ioo (0:ℝ) 1} {hT : 1 ≤ T}
local notation "M₀" => Table.net G p₁
local notation "s₀" => Level.orbit p₁
local notation "κ" => Loop.Ratio.radius p₁
local notation "F₀" => Window.innerForm (Table.net G p₁) G.vacuum (Loop.Ratio.radius p₁)
    (Dyadic.step t) w b i₀ o₀
local notation "W₀" => Echo.amplitude j G.vacuum
    (Window.innerForm (Table.net G p₁) G.vacuum (Loop.Ratio.radius p₁)
    (Dyadic.step t) w b i₀ o₀)
variable [TopologicalSpace.SeparableSpace H]
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν S p) (hn : Q.toMeasure ≠ Measure.dirac (0 : Field 2))
    (r : Echo.Sample G j e hΔ hT x p₁ t)
    (hP : Pair (Table.net G p₁) (radius p₁) w b δ i₀ o₀)
    (ha : Select.Aligned (radius p₁) t (ball w b))


include hν hS hp hQ hn r hP ha

theorem same (h : Pair M₀ κ w b δ' i o) (a : Test Q c) :
    Echo.amplitude j G.vacuum (innerForm M₀ G.vacuum κ (step t) w b i o) a = W₀ a := by
  rw [Echo.amplitude,Echo.amplitude]
  apply congrArg (((‖a.wave‖:ℂ)*2) * ·)
  apply Echo.congr
  intro α hα
  have ht := (Stabilizer.test hν hS hp hQ hn r a α hα).2.scene
  exact (Stabilizer.one ht h r.record.sample.step ha).trans
    (Stabilizer.one ht hP r.record.sample.step ha).symm

open Loop.Time

theorem reverse {τ : ℕ → ℝ} {V : Filter Light.Index}
    (q : Lower.Source G τ V) (hd : Cell.Dilates G)
    (h : Pair M₀ κ w b δ' i o) (a : Test Q c) :
    Echo.amplitude j G.vacuum (outerForm M₀ G.vacuum κ (step t) w b i o)
      (a.circle e (s₀ • w) (mul_pos r.record.sample.state.scale hP.target.positive)) = W₀ a :=
  (Stabilizer.exchange hν hS hp hQ hn r q hd h ha a).2.trans
    (same hν hS hp hQ hn r hP ha h a)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Accuracy
end
