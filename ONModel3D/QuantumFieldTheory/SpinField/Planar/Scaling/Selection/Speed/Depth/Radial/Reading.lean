module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Stationary
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Transfer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Layer.Visit

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial

open Filter Module Asymptotics Meet Selection.Path Selection.Path.Series
open Residue (ReferenceData Observations)
open scoped Topology

variable {ι : Type} [Fintype ι] [DecidableEq ι] {X E V U H : Type*} {T : ℝ → Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup H]
    [∀ η, NormedAddCommGroup (T η)] [∀ η, NormedSpace ℝ (T η)]
    {S : ReferenceData X E V U T} {b : Basis ι ℝ X} {F : ι → MvPowerSeries ι ℂ}
    {h : X → H} {l : Filter ℕ} {w : ℕ → ℝ}
    {Λ : Type*} {read : Λ → X} {channel : Λ → Λ}
    {raw : Family ℕ X V} {u : Family ℕ X X}
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {A : V → G →L[ℝ] U} {C : V → G →L[ℝ] V}
    {R : Family ℕ X (X →L[ℝ] G)} {d : ℕ → X}

open Move Secant

open MeasureTheory
variable {Ω D Y : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [NormedAddCommGroup D] [NormedSpace ℝ D] [CompleteSpace D]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {z : ℕ → V} {r : ℕ → X →L[ℝ] G}
    {e : Chart.Equation (S.Z 0) G D Y}
    {I : Insertion μ (S.Z 0) S.L e.period A C}

/-- Raw measurements at the coarse cost. The detection estimate is
proved for each measured cost after the observations are given. -/
structure Reading (e : Chart.Equation (S.Z 0) G D Y)
    (I : Insertion μ (S.Z 0) S.L e.period A C)
    (b : Basis ι ℝ X) (F : ι → MvPowerSeries ι ℂ) (h : X → H)
    (read : Λ → X) (channel : Λ → Λ) (l : Filter ℕ) (w : ℕ → ℝ)
    (z : ℕ → V) (r : ℕ → X →L[ℝ] G) (d : ℕ → X) where
  raw : Family ℕ X V
  u : Family ℕ X X
  R : Family ℕ X (X →L[ℝ] G)
  contact : Observations l b F w h S.Z read channel raw u ∧
    Adjacent l w d raw ∧ Adjacent l w d u
  letter : BoundedCoeff l u
  initial : ∀ n, origin (u n) = d n
  table : ∀ᶠ n in l, (origin (raw n) = z n ∧ origin (R n) = r n) ∧
    (origin (raw (n+1)) = z (n+1) ∧ origin (R (n+1)) = r (n+1))
  upper : d =O[l] w
  rank : Nondegenerate l R
  response : BoundedCoeff l R ∧ BoundedCoeff l (fun n => R (n+1)) ∧
    Translates l w d R (fun n => R (n+1))
  period : e.Sample l w raw u R
  kernel : Family ℕ X (G →L[ℝ] U)
  evaluates : Evaluates l w raw I.full kernel
  insertion : Modulo l w u (derivative (Move.read S.L raw)) (kernel ⋄ R)


variable (v : Reading (S := S) e I b F h read channel l w z r d)
    (hw : ∀ n, 0 < w n) (ht : Tendsto w l (𝓝 0)) {k : ℕ}

/-- Change precision with all formal coefficients and all measured
period rows fixed. The floor below the active range is a chosen power
of the original square-summable speed. -/
def Reading.visit (hk : 0 < k) :
    Layer.Visit (S := S) e I b F h read channel l (Measured.cost d w k)
      (fun n => w n ^ k) z r d := by
  have hwu := Measured.upper ht hk v.upper
  have hu := Transfer.positiveScale hw ht hk v.upper
  have hpow : (fun n => w n ^ k) =O[l] Measured.cost d w k := Transfer.allowance hw
  obtain ⟨ho,hraw,hu'⟩ := v.contact
  exact {
    raw := v.raw
    u := v.u
    R := v.R
    contact := ⟨Stationary.observations ho ⟨.of_forall hw,ht⟩ hu hk hwu hpow,
      Transfer.adjacent hraw hpow,Transfer.adjacent hu' hpow⟩
    letter := v.letter
    initial := v.initial
    table := v.table
    upper := Measured.displacement hw d k
    detected := Measured.detect l d w k
    rank := v.rank
    response := ⟨v.response.1,v.response.2.1,Transfer.translates v.response.2.2 hpow⟩
    period := Transfer.sample v.period hwu hpow
    kernel := v.kernel
    evaluates := Transfer.evaluates v.evaluates hwu hpow
    insertion := Transfer.modulo v.insertion hpow }

include v hw ht

theorem Reading.next (hnext : (fun n => w (n+1)) =O[l] w) (k : ℕ) :
    (fun n => Measured.cost d w k (n+1)) =O[l] Measured.cost d w k :=
  Measured.next hw ht hnext v.upper ⟨v.u,v.letter,v.initial,v.contact.2.2⟩ k

theorem Reading.increment (k : ℕ) :
    (fun n => z (n+1) - z n) =O[l] Measured.cost d w k := by
  refine (Measured.origin_jump hw ht v.upper v.contact.1.bounded v.contact.2.1 k).congr'
    ?_ EventuallyEq.rfl
  filter_upwards [v.table] with n hn
  rw [hn.1.1,hn.2.1]

omit hw ht in
theorem Reading.limit
    (hz : ∀ i, MvPowerSeries.constantCoeff (F i) = 0)
    (hd : ∀ i j, MvPowerSeries.constantCoeff (MvPowerSeries.pderiv j (F i)) = 0)
    (hZ : AnalyticAt ℝ S.Z 0) :
    Tendsto z l (𝓝 (S.Z 0)) := by
  exact (v.contact.1.finite.first hz hd hZ 0).1.congr' (v.table.mono fun _ hn => hn.1.1)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial
end
