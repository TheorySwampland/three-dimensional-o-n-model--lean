module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Reading.Series
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Reading.Actual
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue.Prepare.Drift

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Reading

open Filter Module Asymptotics Meet Selection.Path Selection.Path.Series
open Residue (ReferenceData Observations)
open scoped Topology

variable {ι : Type} [Fintype ι] [DecidableEq ι] {X : Type} {E V U : Type*} {T : ℝ → Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    [∀ η, NormedAddCommGroup (T η)] [∀ η, NormedSpace ℝ (T η)]
    {S : ReferenceData X E V U T} {b : Basis ι ℝ X} {F : ι → MvPowerSeries ι ℂ}
    {l : Filter ℕ} {w : ℕ → ℝ}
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

open IsLocalRing Residue.Restriction UniqueCFT.Rigidity.Arc

variable [FiniteDimensional ℝ G] [FiniteDimensional ℝ E]
    [CompleteSpace V] [CompleteSpace U] {J : G ≃L[ℝ] E}

variable {κ : Type} [Fintype κ] {h : X → κ → ℝ} {L : ℝ} {g : κ → MvPowerSeries ι ℂ} {f : X → X}

theorem drift [l.NeBot] [l.IsCountablyGenerated]
    (hl : l ≤ atTop) (hw : ∀ n, 0 < w n) (ht : Tendsto w l (𝓝 0))
    (hnext : (fun n => w (n+1)) =O[l] w)
    (hz : ∀ i, MvPowerSeries.constantCoeff (F i) = 0)
    (hd : ∀ i j, MvPowerSeries.constantCoeff (MvPowerSeries.pderiv j (F i)) = 0)
    (hZ : AnalyticAt ℝ S.Z 0)
    (hdim : finrank ℝ X = finrank ℝ G)
    (hA : AnalyticAt ℝ A (S.Z 0)) (hC : AnalyticAt ℝ C (S.Z 0))
    (hJ : S.P.comp (A (S.Z 0)) = J.toContinuousLinearMap)
    {op : Operator E T} (hb : ∃ K, op.Bounds K)
    (hcomp : ∀ᶠ x in 𝓝 (S.Z 0), (Layer.calibrated S J A e.period).Compatible op x)
    (hf : AnalyticAt ℝ f 0) (hint : ∀ j, Dependent F (g j))
    (hmod : ∀ i, F i - scalar (residual b f i) ∈
      maximalIdeal (MvPowerSeries ι ℂ) * Ideal.span (Set.range g))
    (hf₀ : f 0 = 0) (ha : ∀ i, AnalyticAt ℝ (fun x => h x i) 0)
    (hL : 0 < L) (hforce : ∀ᶠ x in 𝓝 0, ‖h x‖ ≤ L * ‖f x‖ ∧ ‖f x‖ ≤ L * ‖h x‖)
    (hvis : ∀ σ : ℕ → ℕ, Tendsto σ atTop l →
      Nonempty (Reading (S := S) e I b F h read channel (map σ atTop) w z r d))
    (k : ℕ) (hk : 0 < k) :
    let u := Measured.cost d w k
    u =O[l] w ∧ (fun n => z (n+1) - z n) =O[l] u ∧
      ∃ ψ : E → X, ∃ c > (0 : ℝ), ∃ a ≥ (0 : ℝ),
        Drift l (ψ ∘ Layer.point S C z r d) u (fun n => w n ^ k) f c a := by
  obtain ⟨hu,hj,hn⟩ := bounds hw ht hnext hvis hk
  refine ⟨hu,hj,Residue.Prepare.drift X Λ
    (S := (Layer.calibrated S J A e.period).replace f)
    (x := Layer.point S C z r d) (ε := fun n => w n ^ k) hl ha hZ hf hf₀
    (hdim.trans J.toLinearEquiv.finrank_eq) hL hforce
    (hu.trans_tendsto ht) (Measured.positive hw d k) hn ?_⟩
  intro σ hσ m
  obtain ⟨v⟩ := hvis σ hσ
  exact v.actual hw (ht.mono_left hσ) hk hz hd hZ hdim hA hC hJ hb hcomp hf hint hmod m

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Reading
end
