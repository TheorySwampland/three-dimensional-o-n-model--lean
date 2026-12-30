module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Strong.Source.Trim
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Strong.Actual.Screened
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Source
import Mathlib.Tactic.Linarith

/-! It suffices to realize compact source fields and to estimate their
finite records. The cutoff is chosen after fixing the spacing limit,
the strength and the physical width. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Strong

open Critical Filter MeasureTheory Real Set
open Critical.Interaction (radius)
open QFTInfra.Foundation (Point)
open Planar.Recovery.Plane (future space)
open NonGaussian (betaChi)
open scoped Topology ContDiff

variable {Q : FieldLaw 2} {Δ c A : ℝ} {F : Point 2 → ℝ}
    {hu : Stress.UnitCovariance (Q.map fun w => c • w) Δ}
    {X : Lp ℝ 2 Q.toMeasure}

open Critical.Interaction (Scales)
open Equator.Loop.Time.Light
open UniqueCFT.Modular.Inclusion (Ground)
open UniqueCFT.Entropy.Pulse (planeNet)
open Condition.Quantum (state)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {a : ℕ → Spacing}
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {U : Ultrafilter ℕ} {V : Ultrafilter Index}
    {t : ℕ → ℝ} {K b ε : ℝ}

def CompactScreen (hu : Stress.UnitCovariance (Q.map fun w => c • w) Δ)
    (J : H →ₗᵢ[ℂ] Ultra.Space V Wave.Layer) (j : space Q →ₗᵢ[ℂ] H)
    (t : ℕ → ℝ) (U : Ultrafilter ℕ) (F : Point 2 → ℝ) (K b ε : ℝ) : Prop :=
  ∀ᶠ n in atTop, ∀ (Y : Lp ℝ 2 Q.toMeasure) (hy : MemLp (fun w => exp (Y w)) 2 Q.toMeasure),
    DensityReads hu (future.indicator (trimmed n F)) Y →
    ∃ f, Ultra.vector V (state f) = J (j (fieldSource hy)) ∧
      ∀ᶠ i in U, ∀ᶠ m in atTop, Screen (Real.exp (-t i)) (f i m) K b ε

variable {J : H →ₗᵢ[ℂ] Ultra.Space V Wave.Layer} {j : space Q →ₗᵢ[ℂ] H}
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)

include hν hS in
theorem CompactScreen.pass (ha : Vanishing a) (hl : Tendsto (fun n => law ν S z (a n)) atTop (𝓝 Q))
    (hn : Q.toMeasure ≠ Measure.dirac (0 : Field 2))
    (hr : FirstZero.RegularLaw (Q.map fun w => c • w)) (hΔ : Δ ∈ Ioo (0:ℝ) 1)
    (h : Upper (3-Δ) A F) (hA : 0 < A) (hX : DensityReads hu (future.indicator F) X)
    (hx : MemLp (fun w => exp (X w)) 2 Q.toMeasure)
    (hc : CompactScreen hu J j t U F K b ε) :
    Screened J t U (j (fieldSource hx)) K b ε := by
  obtain ⟨v,hv,hn',hv'⟩ := compact_sources hν hS ha hl hn hr hΔ h hA hX hx
  refine ⟨fun n => j (v n),(j.continuous.tendsto _).comp hv,
    fun n => (j.norm_map _).trans (hn' n),?_⟩
  unfold CompactScreen at hc
  filter_upwards [hc] with n hm
  obtain ⟨Y,hy,hY,he⟩ := hv' n
  rw [← he]
  exact hm Y hy hY

theorem CompactScreen.spherical {p : RealTest} (hp : p ≠ 0)
    (ha : Vanishing a) (hl : Tendsto (fun n => law ν S (probeUnit ν S p) (a n)) atTop (𝓝 Q))
    (hn : Q.toMeasure ≠ Measure.dirac (0 : Field 2))
    (hQ : Q ∈ clusterLaws ν S p) (hd : Scales Q Δ) {T : ℝ} (hT : 0 < T)
    (hc : CompactScreen (Sphere.calibrate hν hS hp hQ hd).2.1 J j t U
      (fun x => T * Sphere.weight (3-Δ) x) K b ε) :
    Screened J t U (j (Sphere.source hν hS hp hQ hd T)) K b ε := by
  have hΔ := prepare_dimension hν hS hp hQ hd
  have h := Sphere.calibrate hν hS hp hQ hd
  have hf := Upper.spherical (3-Δ) hT.le
  have hx := spherical_reads h.2.1 h.1 hT.le
  have hm := hx.exp_mem hΔ h.2.2 hf hT
  have hs := hc.pass hν hS ha hl hn h.2.2 hΔ hf hT hx hm
  rw [spherical_source hν hS ha hl hn h.2.1 h.2.2 h.1 hm] at hs
  exact hs

variable [CompleteSpace H]

def Narrow (G : Ground H) (ξ : ℝ → H) (_ : ℝ → ℝ) (Δ : ℝ) : Prop :=
  ∀ (K τ : ℝ), 0 < K → τ ∈ Ioo (0:ℝ) 1 → ∀ k : ℕ,
    ∀ᶠ T : ℝ in atTop,
      let M := T^(1/(3-Δ))
      ∀ b : ℝ, M^(-τ) ≤ b → b ≤ 1 →
        Estimates (ξ T) (planeNet G.net) K b (1/(M*b)^k)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Strong
end
