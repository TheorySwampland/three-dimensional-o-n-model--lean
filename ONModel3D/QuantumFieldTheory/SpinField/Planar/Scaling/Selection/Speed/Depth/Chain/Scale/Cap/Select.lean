module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Cap.Drift
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Cap.Probe
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Reading.Series
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Correction

/-! The additive allowance used in the potential estimate is a
power of the magnetic clock. The actual detector displacement is
only required to coincide locally with a null sequence. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Cap

open Radial
open Filter Module Asymptotics Selection.Path Selection.Path.Series
open Residue (ReferenceData Observations)
open scoped Topology

variable {ι : Type} [Fintype ι] [DecidableEq ι] {X : Type} {E V U : Type*} {T : ℝ → Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    [∀ η, NormedAddCommGroup (T η)] [∀ η, NormedSpace ℝ (T η)]
    {P : ReferenceData X E V U T} {b : Basis ι ℝ X} {F : ι → MvPowerSeries ι ℂ}
    {l : Filter ℕ} {w : ℕ → ℝ}
    {Λ : Type*} {read : Λ → X} {channel : Λ → Λ}
    {raw : Family ℕ X V} {u : Family ℕ X X}
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {A : V → G →L[ℝ] U} {C : V → G →L[ℝ] V}
    {d : ℕ → X}

open Move Secant

open MeasureTheory
variable {Ω D Y : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [NormedAddCommGroup D] [NormedSpace ℝ D] [CompleteSpace D]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {z : ℕ → V} {r : ℕ → X →L[ℝ] G}
    {e : Chart.Equation (P.Z 0) G D Y}
    {I : Insertion μ (P.Z 0) P.L e.period A C}

open IsLocalRing Residue.Restriction UniqueCFT.Rigidity.Arc

variable [FiniteDimensional ℝ G] [FiniteDimensional ℝ E]
    [CompleteSpace V] [CompleteSpace U] {J : G ≃L[ℝ] E}

variable {κ : Type} [Fintype κ] {h : X → κ → ℝ} {L : ℝ} {g : κ → MvPowerSeries ι ℂ} {f : X → X}

open Critical NonGaussian UniqueCFT.Rigidity
variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
    {Q : FieldLaw 2} {H : ℝ → ℝ} {s₀ ℓ β : ℝ}
    {M : X → X →L[ℝ] X →L[ℝ] ℝ}

theorem select
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (hQ : Q ∈ clusterLaws ν S p) (hℓ : 0 < ℓ) (hβ : 0 < β) (hH : Envelope H ℓ)
    (hv : ∀ i, Bound H β (measurement ν S p i ∘ spacing))
    (hz : ∀ i, MvPowerSeries.constantCoeff (F i) = 0)
    (hd : ∀ i j, MvPowerSeries.constantCoeff (MvPowerSeries.pderiv j (F i)) = 0)
    (hZ : AnalyticAt ℝ P.Z 0)
    (hdim : finrank ℝ X = finrank ℝ G)
    (hA : AnalyticAt ℝ A (P.Z 0)) (hC : AnalyticAt ℝ C (P.Z 0))
    (hJ : P.P.comp (A (P.Z 0)) = J.toContinuousLinearMap)
    {op : Operator E T} (hb : ∃ K, op.Bounds K)
    (hcomp : ∀ᶠ x in 𝓝 (P.Z 0), (Layer.calibrated P J A e.period).Compatible op x)
    (hf : AnalyticAt ℝ f 0) (hint : ∀ j, Dependent F (g j))
    (hmod : ∀ i, F i - scalar (residual b f i) ∈
      maximalIdeal (MvPowerSeries ι ℂ) * Ideal.span (Set.range g))
    (hrel : Relative M f) (ha : ∀ i, AnalyticAt ℝ (fun x => h x i) 0)
    (hL : 0 < L) (hforce : ∀ᶠ x in 𝓝 0, ‖h x‖ ≤ L * ‖f x‖ ∧ ‖f x‖ ≤ L * ‖h x‖)
    (ho : Identifies ν S p Q s₀ ℓ z (P.Z 0))
    (hlocal : ∃ r : ℕ → X, Tendsto r atTop (𝓝 0) ∧ r =ᶠ[Depth.visit ν S p Q s₀ ℓ] d)
    (hvis : ∀ σ : ℕ → ℕ, Tendsto σ atTop atTop →
      HasFieldLimit atTop (fun j => law ν S (probeUnit ν S p) (mesh s₀ ℓ (σ j))) Q →
      Nonempty (Reading (S := P) e I b F h read channel (map σ atTop)
        (Measured.cost d (cost H β s₀ ℓ) 1) z r d)) :
    HasFieldLimit atBot (law ν S (probeUnit ν S p)) Q ∧ clusterLaws ν S p = {Q} := by
  let l := Depth.visit ν S p Q s₀ ℓ
  let u := cost H β s₀ ℓ
  have hl : l ≤ atTop := inf_le_left
  have hne : l.NeBot := recurrent hν hS hp hQ hℓ hβ hH hv _
  have : l.IsCountablyGenerated := probe_visit_countablyGenerated hν hS hp (vanishing_mesh _ hℓ) _
  have hr (σ : ℕ → ℕ) (hσ : Tendsto σ atTop l) :
      Nonempty (Reading (S := P) e I b F h read channel (map σ atTop)
        (Measured.cost d u 1) z r d) := by
    obtain ⟨hσ',hq⟩ := (tendsto_probe_visit_iff hν hS hp (vanishing_mesh s₀ hℓ)).mp hσ
    exact hvis σ hσ' hq
  obtain ⟨y,hy,he⟩ := hlocal
  have hd₀ : Tendsto d l (𝓝 0) := (hy.mono_left hl).congr' he
  have hu : ∀ n, 0 < u n := fun _ => add_pos_of_nonneg_of_pos (hH.nonneg _) (error_pos _ _)
  have ht : Tendsto u atTop (𝓝 0) := hH.tendsto_cost s₀ hℓ hβ
  have hn := (hH.next_cost s₀ hℓ hβ).mono hl
  have hread := Reading.table_limit hz hd hZ hr
  refine Cap.local_probe hν hS hp hQ hℓ hβ hH hv hrel hf hread ho ?_
  intro k hk
  obtain ⟨hjump,ψ,hd'⟩ := Cap.drift hl hu (ht.mono_left hl) hd₀ hn hz hd hZ hdim
    hA hC hJ hb hcomp hf hint hmod hrel.vanishes ha hL hforce hr k hk
  refine ⟨Measured.cost d u k,ψ ∘ Layer.point P C z r d,fun n => (Measured.positive hu d k n).le,
    ⟨Measured.cost y u k,fun n => (Measured.positive hu y k n).le,
      (positiveScale hu ht hy hk).zero,?_⟩,hjump,hd'⟩
  refine (isBigO_refl (Measured.cost y u k) l).congr' ?_ EventuallyEq.rfl
  exact he.mono fun n hn => congrArg (fun x : X => ‖x‖ + u n ^ k) hn

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Cap
