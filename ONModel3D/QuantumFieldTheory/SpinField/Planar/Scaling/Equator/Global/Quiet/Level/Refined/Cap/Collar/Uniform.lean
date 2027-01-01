module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Collar.Grid
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Passage.Exterior
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! One decaying price works for the entire sequence of compact spherical sources at each physical placement. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Collar


open Critical Critical.Interaction Filter MeasureTheory NonGaussian
open Equator.Loop.Time
open Light.Plane (nested_le)
open QFTInfra.Foundation (Point)
open Planar.Recovery.Plane (Realization future)
open Planar.Recovery.Plane.Embedding (j j_vacuum)
open UniqueCFT.Modular.Inclusion (Kinematics)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {t : ℕ → ℝ} {U : Ultrafilter ℕ} {V : Ultrafilter (ℕ × ℕ)}
    {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {Q : FieldLaw 2} {π : ℕ → Ξ → SpinConfiguration 2} {G : Ξ → Field 2}
    {S : LatticeFamily} {p : RealTest} {a : ℕ → Spacing}
    (r : Realization ρ ν.toMeasure Q π G (fun n => Planar.Recovery.Strong.Mesh.field S (probeUnit ν S p) (a n)))
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (ha : Vanishing a) (hl : Tendsto (fun n => law ν S (probeUnit ν S p) (a n)) atTop (𝓝 Q))
    (hn : Q.toMeasure ≠ Measure.dirac (0 : Field 2))
    (hu : (U : Filter ℕ) ≤ atTop) (hv : (V : Filter (ℕ × ℕ)) ≤ atTop.curry atTop)
    (ht : Tendsto t atTop atTop) (he : ∀ n, (a n).val = (Real.exp (t n))⁻¹)

local notation "j₀" => j r hν hS ha hl hn hu (nested_le U hv) ht he
local notation "P₀" => Planar.Recovery.Plane.Physical.ground hν hS ha hl hn hu hv ht he

open Planar.Recovery.Plane (space past halfSpace recordSpace)
open UniqueCFT.Entropy.Pulse (planeNet)
open Metric Set
open UniqueCFT.Entropy.Sector (Rays)
open UniqueCFT.Modular.Sector (DiskLaw)

theorem uniform {c Δ T : ℝ} (hd : Scales Q Δ) (hc : Stress.ConformalLaw Q Δ)
    (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν S p) (K : Kinematics P₀)
    (hD : DiskLaw P₀) (hY : Rays P₀) (hC : Corner.Circles P₀)
    (hunit : Stress.UnitCovariance (Q.map fun w => c • w) Δ)
    (hΔ : Δ ∈ Ioo (0:ℝ) 1) (hg : FirstZero.RegularLaw (Q.map fun w => c • w))
    (hT : 1 ≤ T)
    (hlo : 1/2 < Δ) (hnet : Seamless (planeNet (P₀).net)) (hcir : Corner.Circles P₀)
    (hdet : Read.Dyadic.Regional P₀) (hΩ : ‖(P₀).vacuum‖ = 1)
    {x : Light.Plane.Hilbert hν (nested_le U hv) (ht.mono_left hu)}
    (h : Passage.SphereLimit P₀ (fun n => j₀ (source hunit hΔ hg (zero_lt_one.trans_le hT) n)) x) (l : ℝ) (hl' : 0 < l) :
    Passage.Uniform (placed (planeNet (P₀).net) l) (P₀).vacuum (fun n => j₀ (source hunit hΔ hg (zero_lt_one.trans_le hT) n)) := by
  let : TopologicalSpace.SeparableSpace
      (Light.Plane.Hilbert hν (nested_le U hv) (ht.mono_left hu)) :=
    Planar.Recovery.Plane.Physical.separable hν hS ha hl hn hu hv ht he
  have href := Disk.physical_reflections r hν hS ha hl hn hu hv ht he hp hd hc K hD hY hC
  obtain ⟨q,hq⟩ := Removal.select hlo hΔ.2
  have hb := Supply.physical r hν hS ha hl hn hu hv ht he hp hQ K href.covers
    hunit hΔ hg (zero_lt_one.trans_le hT) (l*6)
  obtain ⟨C,B,h₁,h₂,h₃⟩ := Passage.exterior_family hΔ hg hq
    (F := fun n => ⇑(test (3-Δ) T n)) (fun n => upper ((zero_lt_one.trans_le hT)).le (3-Δ) n) (zero_lt_one.trans_le hT) hl' hb
    (x := (fun n => j₀ (source hunit hΔ hg (zero_lt_one.trans_le hT) n)))
    (fun n {_ _ _} a he' h₀ h₁ {_} hY hy =>
      Scaled.physical r hν hS ha hl hn hu hv ht he hp hQ K href.covers
        hΔ hg (by positivity) (upper ((zero_lt_one.trans_le hT)).le (3-Δ) n) hT a he' (reads hunit ((zero_lt_one.trans_le hT)).le n)
        hY h₀ h₁ (finite hunit hΔ hg (zero_lt_one.trans_le hT) n) hy)
  obtain ⟨J,hJ⟩ := h.prepare (l*10) (by positivity)
  have hf : Passage.Stream (placed (planeNet (P₀).net) l (ball 0 10)) (P₀).vacuum (fun n => j₀ (source hunit hΔ hg (zero_lt_one.trans_le hT) n)) x J := by
    rw [Scalar.position hl',smul_zero]
    exact hJ
  have hd := (Read.Dyadic.detects hnet hcir hdet).placed hl'
  exact Passage.decay (hnet.placed hl') hd hΩ h₃
    (Passage.residual (hnet.placed hl') hΩ hf.units
      (fun _ h => Residual.budget hnet hcir hdet hl' h) hf.prepares hf.positive h₁ hq.one)
    h₂ h₁ hq.one (by linarith only [hq.low,hΔ.2])

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Collar
end
