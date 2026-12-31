module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Mirror

/-! A single level of the experiment controls both its linear
tilt and its cell-to-cell dependence. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure

open Reference Reference.Tuning Filter Finset Real
open scoped Topology Classical

open Reference.Boundary
open Response (Normalized)
open Locality (conjugate reweight)

variable {m : ℕ} {V E : Fin (m+1) → Type*}
    [∀ i, NormedAddCommGroup (V i)] [∀ i, NormedSpace ℝ (V i)] [∀ i, CompleteSpace (V i)]
    [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)] [∀ i, CompleteSpace (E i)]
    {D : Chain ℝ V E} {ρ C δ : ℝ}
    {J : E 0 →L[ℝ] V 0} {L : ∀ j : Fin m, V j.castSucc →L[ℝ] V j.succ}

open Critical
open Reference.Observation (Grid)
variable {n : ℕ} {I : Type} [Fintype I]
    {p : Seminorm ℝ (SpinTest 2)} {t : Fin n → Fin n → ℝ} {H K u : ℝ}

open Letter.Packet.Field.Plane (mirrorTest)
open Locality (Transport)

variable {X : Type} [MetricSpace X] {a : Schedule} {R : Mesh I X}
    {B d τ : ℝ} {N : ℕ} {Q : FieldLaw 2} {M : SpinTest 2 → ℝ}

structure Window (a : Schedule) (W : Grid n I) (p : Seminorm ℝ (SpinTest 2))
    (d : ℝ) (N : ℕ) (t : Fin n → Fin n → ℝ)
    (link : Fin n → Fin n → I → Field 2) : Prop where
  linear : ∀ f, p f ≤ 1 → ∀ i,
    W.size (fun j => (∑ k, link i k j) f) ≤ a.D * a.u d ^ N
  point : ∀ f, p f ≤ 1 → ∀ i j,
    W.size (fun b => link i j b f) ≤
      a.D * exp (-t i j)

def displacement (R : Mesh I X) (τ : ℝ) (N : ℕ) (i j : Fin (R.count N)) :=
  τ * (dist (R.center N i) (R.center N j) / R.radius N)

theorem Location.window_bound (W : Grid n I)
    (q : Location D J L ρ C δ I p t H K)
    (c : Controller D J L ρ C δ) (hd : a.d₀ ≤ d) (hD : 0 ≤ a.D)
    (hb : 0 ≤ W.B) (hw : W.B ≤ B)
    (he : Location.coefficient I B H C δ K ≤ a.D) :
    Window a W p d N t (q.link c (a.u d ^ N)) := by
  have hu := pow_nonneg (a.estimates hd).source N
  have hx := mul_le_mul_of_nonneg_right he hu
  constructor
  · intro f hf i
    exact (q.linear c _ hb hw hu f hf i).trans hx
  intro f hf i j
  have hs := pow_le_one₀ (a.estimates hd).source (a.estimates hd).shrink (n := N)
  exact (q.point c _ hb hw hu f hf i j).trans
    (mul_le_mul_of_nonneg_right (hx.trans (mul_le_of_le_one_right hD hs)) (Real.exp_pos _).le)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure
end
