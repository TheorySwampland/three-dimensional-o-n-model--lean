module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Reflection.Compare
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Chart

/-! Read each period along a single list of marked probes and assemble the
pairing test needed for a chart. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period

section Pairing
open Filter Module Terminal UniqueCFT.Rigidity
open UniqueCFT.Rigidity.Arc (Jet inducedGroup inducedSpace)
open scoped Topology

variable {ι : Type} [Fintype ι] {n : ℕ} {τ : ℝ}
    {U : Operator ι n} {G : ℕ → Table ι (Jet ℂ n)} {K : ι → Column ι n}
/-- The quotient uses the same table at the second radius for both
motions. The two remainders are projected before passing to the limit. -/
def Radii (τ : ℝ) (U : Operator ι n) (K : ι → Column ι n) (G : ℕ → Table ι (Jet ℂ n))
    (r : ℕ → ℝ) (J : ℕ → Table ι (Jet ℂ n)) : Prop :=
  Tendsto r atTop (𝓝 1) ∧ (∀ᶠ s in atTop, 1 < r s) ∧
  ∀ i j, ∀ a b : ℕ, a+b < n → ∀ L : Dual ℂ (Jet ℂ n),
    let D := Axis.rate τ U
    let u := (D^a) (K i)
    let v := (D^b) (K j)
    let d := fun s => (r s - 1)⁻¹ • ((r s ^ 6) • Axis.pair (J s) u v - Axis.pair (G s) u v)
    Tendsto (fun s => L (d s - (Axis.pair (G s) (D u) v + Axis.pair (G s) u (D v))))
      atTop (𝓝 0) ∧
    Tendsto (fun s => L (d s - 2 • Axis.pair (G s) u (D v))) atTop (𝓝 0)

theorem Radii.marked {r : ℕ → ℝ} {J : ℕ → Table ι (Jet ℂ n)}
    (h : Radii τ U K G r J) : Marked τ U K G := by
  intro i j a b hab L
  obtain ⟨h₁,h₂⟩ := h.2.2 i j a b hab L
  have ht := h₂.sub h₁
  rw [sub_self] at ht
  refine ht.congr fun s => ?_
  rw [← map_sub,sub_sub_sub_cancel_left,two_smul,add_sub_add_right_eq_sub,
    pow_succ' (Axis.rate τ U) a,pow_succ' (Axis.rate τ U) b,mul_apply_eq_comp,mul_apply_eq_comp]

end Pairing

open Filter Module Terminal Measured MvPowerSeries
open UniqueCFT.Rigidity.Arc (Jet RealJet QuotientRing)
open _root_.UniqueCFT.Rigidity.Arc.QuotientRing (residue)
open scoped Topology

variable {ι α : Type} [Fintype ι] [DecidableEq ι] {n M : ℕ} {F : ι → MvPowerSeries ι ℝ}
    {T : Observation ι α} {G : Table ι ℝ} {hz : ∀ i, constantCoeff (F i) = 0}

theorem Cotangent.Record.test_of_radii (r : Cotangent.Record T F hz M)
    (hd : ∀ i j, constantCoeff (pderiv j (F i)) = 0)
    (B : ℕ → Table ι (QuotientRing ι F M)) (hs : ∀ s i j, B s i j = B s j i)
    (ht : ∀ i j, Tendsto (fun s => residue F M hz (B s i j)) atTop (𝓝 (G i j)))
    (ha : ∀ k ≤ M, ∀ ψ : QuotientRing ι F M →ₐ[ℝ] RealJet k,
      ∃ τ : ℝ, τ ≠ 0 ∧ ∃ (radii : ℕ → ℝ) (J : ℕ → Table ι (QuotientRing ι F M)),
        Radii τ (1 + columns (project ψ (Cotangent.feedback T r.value)))
          (project ψ r.mark) (fun s => project ψ (B s)) radii (fun s => project ψ (J s))) :
    Nonempty (Test F T hz G M) := by
  refine r.test_of_marked hd B hs ht ?_
  intro k hk ψ
  obtain ⟨τ,hτ,ρ,J,h⟩ := ha k hk ψ
  exact ⟨τ,hτ,h.marked⟩

/-- A single pair of radius tables can be used for all jet readings.
Only the quotient observations at the original radius need an ordinary limit. -/
structure Readout (T : Observation ι α) (F : ι → MvPowerSeries ι ℝ)
    (hz : ∀ i, constantCoeff (F i) = 0) (G : Table ι ℝ) (M : ℕ) where
  record : Cotangent.Record T F hz M
  base : ℕ → Table ι (QuotientRing ι F M)
  next : ℕ → Table ι (QuotientRing ι F M)
  symmetric : ∀ s i j, base s i j = base s j i
  ordinary : ∀ i j, Tendsto (fun s => residue F M hz (base s i j)) atTop (𝓝 (G i j))
  step : ℝ
  step_ne : step ≠ 0
  radius : ℕ → ℝ
  observed : ∀ k ≤ M, ∀ ψ : QuotientRing ι F M →ₐ[ℝ] RealJet k,
      Radii step (1 + columns (project ψ (Cotangent.feedback T record.value)))
        (project ψ record.mark) (fun s => project ψ (base s)) radius (fun s => project ψ (next s))

theorem Readout.test (r : Readout T F hz G M)
    (hd : ∀ i j, constantCoeff (pderiv j (F i)) = 0) : Nonempty (Test F T hz G M) :=
  r.record.test_of_radii hd r.base r.symmetric r.ordinary
    fun k hk ψ => ⟨r.step,r.step_ne,r.radius,r.next,r.observed k hk ψ⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period
end

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection

open Critical NonGaussian Filter MeasureTheory Module Reference Letter Selection.Residue MvPowerSeries
open UniqueCFT.Rigidity.Arc (Dependent scalar)
open scoped Topology

variable {A ι X α : Type} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [Fintype ι] [DecidableEq ι] {c : ℕ} {K : Channel c A} {b : Basis ι ℝ X}
    {D : Detector A X} {P : Letter.Pattern A → MvPowerSeries ι ℝ} {q : Letters A}
    {O : Terminal.Observation ι α} {G : X →L[ℝ] X →L[ℝ] ℝ}
    {E U V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup U] [NormedSpace ℝ U] [CompleteSpace U]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {T : ℝ → Type*} [∀ η, NormedAddCommGroup (T η)] [∀ η, NormedSpace ℝ (T η)]
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
    {Q : FieldLaw 2} {H : ℝ → ℝ} {s₀ ℓ β : ℝ} {x : ℕ → E}
    {R : ReferenceData X E V U T}

theorem HasChart.of_reflection
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (hs : 0 ≤ s₀) (hℓ : 0 < ℓ) (hβ : 0 < β) (hH : Speed.Envelope H ℓ)
    (hv : ∀ i, Speed.Bound H β (measurement ν S p i ∘ Speed.spacing))
    (hZ : AnalyticAt ℝ R.Z 0) (hdim : Module.finrank ℝ X = Module.finrank ℝ E)
    (a : Experiment K b D P q)
    (t : ι → ℝ) (hx : ∀ i, column b D _ P i = C (t i) + MvPowerSeries.X i)
    (ho : Scale.OneLoss O)
    (ht : ∀ M, Nonempty (Period.Readout O (force K b D P) a.zero (fun i j => G (b j) (b i)) M))
    (hG : ∀ u : X, u ≠ 0 → 0 < G u u)
    (hvis : ∀ r (g : Fin r → (ι → ℝ) → ℝ), (∀ i, AnalyticAt ℝ (g i) 0) →
      (∀ z, z ∈ Ideal.span (Set.range fun i => scalar (g i)) ↔
        Dependent (Experiment.drift K b D P) z) →
      ∀ σ : ℕ → ℕ, Tendsto σ atTop atTop →
      HasFieldLimit atTop (fun j => law ν S (probeUnit ν S p) (Speed.mesh s₀ ℓ (σ j))) Q →
      R.D (R.Z 0) = 0 ∧ Nonempty (Layer R b (Experiment.drift K b D P)
        (fun z i => g i (b.equivFunL z)) (map σ atTop) x (Speed.cost H β s₀ ℓ)
        (Speed.error β ∘ Speed.time s₀ ℓ) X (Letters A))) :
    HasChart ν S p Q := by
  refine HasChart.of_period hν hS hp hs hℓ hβ hH hv hZ hdim a t hx ho ?_ hG hvis
  intro M
  obtain ⟨r⟩ := ht M
  exact r.test a.flat

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection
end
