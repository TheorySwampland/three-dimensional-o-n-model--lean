module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Cap.Price
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Reading
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue.Layer.Actual
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue.Fixed.Leading

/-! Transfer a reading at the first measured cost to any positive order
of the time allowance. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Cap

open Asymptotics Filter MeasureTheory Module Radial
open Residue (ReferenceData)
open Selection.Path.Move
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
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {A : V → G →L[ℝ] U} {C : V → G →L[ℝ] V} {d : ℕ → X}
    {Ω D Y : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [NormedAddCommGroup D] [NormedSpace ℝ D] [CompleteSpace D]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {z : ℕ → V} {r : ℕ → X →L[ℝ] G}
    {e : Chart.Equation (S.Z 0) G D Y}
    {I : Insertion μ (S.Z 0) S.L e.period A C}

def visit (v : Reading (S := S) e I b F h read channel l (Measured.cost d w 1) z r d)
    (hw : ∀ n, 0 < w n) (ht : Tendsto w l (𝓝 0)) (hd : Tendsto d l (𝓝 0)) {k : ℕ}
    (hk : 0 < k) :
    Layer.Visit (S := S) e I b F h read channel l (Measured.cost d w k)
      (fun n => w n ^ k) z r d := by
  obtain ⟨hwu, hpow⟩ := price hw ht hd hk
  have hu := positiveScale hw ht hd Nat.one_pos
  have hρ := positiveScale hw ht hd hk
  obtain ⟨ho, hraw, hletter⟩ := v.contact
  exact {
    raw := v.raw
    u := v.u
    R := v.R
    contact := ⟨Stationary.observations ho hu hρ hk hwu hpow,
      Transfer.adjacent hraw hpow, Transfer.adjacent hletter hpow⟩
    letter := v.letter
    initial := v.initial
    table := v.table
    upper := Measured.displacement hw d k
    detected := Measured.detect l d w k
    rank := v.rank
    response := ⟨v.response.1, v.response.2.1, Transfer.translates v.response.2.2 hpow⟩
    period := Transfer.sample v.period hwu hpow
    kernel := v.kernel
    evaluates := Transfer.evaluates v.evaluates hwu hpow
    insertion := Transfer.modulo v.insertion hpow }

theorem increment (v : Reading (S := S) e I b F h read channel l (Measured.cost d w 1) z r d)
    (hw : ∀ n, 0 < w n) (ht : Tendsto w l (𝓝 0)) (hd : Tendsto d l (𝓝 0))
    (k : ℕ) (hk : 0 < k) :
    (fun n => z (n + 1) - z n) =O[l] Measured.cost d w k :=
  (v.increment (Measured.positive hw d 1) (positiveScale hw ht hd Nat.one_pos).zero k).trans
    ((Measured.displacement (l := l) hw d k).norm_left.add (price hw ht hd hk).2)

open IsLocalRing Residue.Restriction UniqueCFT.Rigidity.Arc

variable [FiniteDimensional ℝ G] [FiniteDimensional ℝ E]
    [CompleteSpace V] [CompleteSpace U] {J : G ≃L[ℝ] E}
    {κ : Type} {g : κ → MvPowerSeries ι ℂ} {f : X → X}

theorem actual [l.NeBot]
    (v : Reading (S := S) e I b F h read channel l (Measured.cost d w 1) z r d)
    (hw : ∀ n, 0 < w n) (ht : Tendsto w l (𝓝 0)) (hd : Tendsto d l (𝓝 0)) {k : ℕ}
    (hk : 0 < k) (hz : ∀ i, MvPowerSeries.constantCoeff (F i) = 0)
    (hdconst : ∀ i j, MvPowerSeries.constantCoeff (MvPowerSeries.pderiv j (F i)) = 0)
    (hZ : AnalyticAt ℝ S.Z 0)
    (hdim : finrank ℝ X = finrank ℝ G)
    (hA : AnalyticAt ℝ A (S.Z 0)) (hC : AnalyticAt ℝ C (S.Z 0))
    (hJ : S.P.comp (A (S.Z 0)) = J.toContinuousLinearMap)
    {op : Path.Operator E T} (hb : ∃ K, op.Bounds K)
    (hcomp : ∀ᶠ x in 𝓝 (S.Z 0), (Layer.calibrated S J A e.period).Compatible op x)
    (hf : AnalyticAt ℝ f 0) (hint : ∀ j, Dependent F (g j))
    (hmod : ∀ i, F i - scalar (residual b f i) ∈
      maximalIdeal (MvPowerSeries ι ℂ) * Ideal.span (Set.range g))
    (m : ℕ) :
    Nonempty (Residue.Actual ((Layer.calibrated S J A e.period).replace f)
      h l (Layer.point S C z r d) (Measured.cost d w k) (fun n => w n ^ k) m X Λ) := by
  have hρ := positiveScale hw ht hd hk
  obtain ⟨hD, ⟨a⟩⟩ := (visit v hw ht hd hk).layer hz hdconst hZ hρ hdim hA hC hJ hb hcomp
  exact a.actual hz hdconst hZ hD (hdim.trans J.toLinearEquiv.finrank_eq) hρ.zero
    (Measured.positive hw d k) (a.observed.drift.limits a.observed.finite hf hint hmod) m

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Cap
end
