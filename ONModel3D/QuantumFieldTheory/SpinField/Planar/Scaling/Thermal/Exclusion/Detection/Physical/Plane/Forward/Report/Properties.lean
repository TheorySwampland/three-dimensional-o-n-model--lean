module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Forward.Report.Key
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Forward.Report.Index

/-! A finite report uses the same two magnetic alphabets at
all mesh indices. Only the stochastic map out of these alphabets
is allowed to vary at the fixed accuracy. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Forward

open Filter MeasureTheory
open Wall (Pair vacuum)
open Wall.Separation Wall.Separation.Patch
open StatisticalMechanics Critical Uniqueness QFTInfra.Foundation
open NonGaussian (betaChi)
open Recovery.Block (Contains Generates)
open Recovery.Cell (read Row)
open Metric (ball)
open Turn (center level)
open Selection.Network.Eliminate.Origin.Outside (turn turn_preserving turn_embedding)
open scoped Classical Topology

variable {ν : ProbabilityMeasure Patch.Spin} {S : LatticeFamily} {p : RealTest}
    {u : ℕ → ℕ} {Q : FieldLaw 2} {h : Realizes ν S p u Q}
    {t w s d a : ℝ} {D E : Set (Point 2)} {b c : ℕ → Recovery.Cut}
    {U : Ultrafilter ℕ} {m k : ℕ} {ι : Type*} {l : Filter ι} {j : ι → ℕ}
    {P : ι → Pair} {W : Ultrafilter ι}

structure FiniteReport (h : Realizes ν S p u Q) (U : Ultrafilter ℕ) (t w s d : ℝ) where
  gap : ℝ
  pos : 0 < gap
  labels : Magnetic.Letters h U (Region.inner t w gap true) (Region.inner t w gap false)
    (Region.zone t w gap true) (Region.zone t w gap false) d
  count : ℕ
  y : ℕ → Row labels.m × Row labels.k → Fin count → ℝ
  unit : ∀ n k r, y n k r ∈ Set.Icc (0:ℝ) 1
  total : ∀ n k, ∑ r, y n k r = 1
  forecast : ∀ᶠ n in (U : Filter ℕ),
    Forecast (Region.localSet h t w s n) (Turn.bandAt h t w s n) (Region.distant h t w s n)
      (fun r σ => y n (key h labels.b labels.c labels.m labels.k n σ) r) (8*d)

theorem indexed_forecast {S I : Type} [Fintype S] {l : Filter ℕ} [l.NeBot]
    (A K Y : ℕ → Set Site) (z : ℕ → Patch.Spin → I)
    (hp : ∀ᶠ n in l, ∃ y : I → S → ℝ, (∀ k s, y k s ∈ Set.Icc (0:ℝ) 1) ∧
      (∀ k, ∑ s, y k s = 1) ∧ Forecast (A n) (K n) (Y n) (fun s σ => y (z n σ) s) d) :
    ∃ y : ℕ → I → Fin (Fintype.card S) → ℝ,
      (∀ n k s, y n k s ∈ Set.Icc (0:ℝ) 1) ∧ (∀ n k, ∑ s, y n k s = 1) ∧
      ∀ᶠ n in l, Forecast (A n) (K n) (Y n) (fun s σ => y n (z n σ) s) d := by
  obtain ⟨y,hy,ho,he⟩ := assign (S := S)
    (fun n (y : I → S → ℝ) => Forecast (A n) (K n) (Y n) (fun s σ => y (z n σ) s) d) hp
  refine ⟨y,hy,ho,?_⟩
  filter_upwards [he] with n hn
  simpa only [Equiv.apply_symm_apply] using hn.relabel (Fintype.equivFin S).symm

namespace FiniteReport

variable (q : FiniteReport h U t w s d)

def output (n : ℕ) (r : Fin q.count) (σ : Patch.Spin) :=
  q.y n (key h q.labels.b q.labels.c q.labels.m q.labels.k n σ) r

theorem split (hS : IsRawField S) (n : ℕ) : Split (q.output n) := by
  refine ⟨fun r => ?_,fun _ => q.total n _⟩
  exact ⟨(measurable_of_countable (fun z => q.y n z r)).comp
    (key_measurable h hS _ _ _ _ _),fun _ => q.unit _ _ _⟩

theorem exterior (hS : IsRawField S) (hw : 0 < w) (ht : 0 < t) :
    ∀ᶠ n in atTop, ∀ r, DependsOn (q.output n r) (Region.chamber t u w n : Set Site)ᶜ := by
  filter_upwards [Region.outside h ht (by positivity : 0 < 3*w/4) (by linarith : 3*w/4 < 11*w/10),
    letter_on h hS q.labels.generates_left q.labels.m,
    letter_on h hS q.labels.generates_right q.labels.k] with n hn hb hc r
  have h₁ : Collar.table h q.labels.left n ⊆ (Region.chamber t u w n : Set Site)ᶜ :=
    fun _ hx hy => (q.labels.left_outer hx).1.not_ge (Metric.mem_ball.mp (hn hy)).le
  have h₂ : Collar.table h q.labels.right n ⊆ (Region.chamber t u w n : Set Site)ᶜ :=
    fun _ hx hy => (q.labels.right_outer hx).1.not_ge (Metric.mem_ball.mp (hn hy)).le
  exact fun _ _ he => congrArg₂ (fun x y => q.y n (x,y) r)
    (hb.mono h₁ he) (hc.mono h₂ he)

theorem inner {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {π : ℕ → Ξ → Patch.Spin} {G : Ξ → Field 2}
    (hs : Turn.Regular Q w s) (hw : 0 < w) (ht : 16*w < t)
    (ho : Turn.outsideRadius w s < 3*w) (r : Collar.Sample h ρ π G)
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hQ : Q.toMeasure ≠ Measure.dirac (0 : Field 2)) (hj : Tendsto j (W : Filter ι) atTop)
    (hm : ∀ᶠ i in (W : Filter ι), 0 < ((fieldMeasure (P i)).mass : ℝ))
    (hp : Accepts h W j t w s P) (v : Fin q.count) :
    InnerDensity h W j t (Turn.face h t w s ∘ j) (sourceScale ∘ P)
      (fun i σ => unitSource (P i) σ * q.output (j i) v σ) := by
  let z := key h q.labels.b q.labels.c q.labels.m q.labels.k ∘ j
  have ha := hp q.gap q.pos q.labels.left q.labels.right q.labels.left_open q.labels.right_open
    q.labels.left_outer q.labels.right_outer _ _ q.labels.generates_left q.labels.generates_right
    q.labels.m q.labels.k
  exact hs.inner hw ht ho r hν hS hQ hj hm (key := z) (fun i => key_measurable h hS _ _ _ _ (j i))
    ha (y := fun i k => q.y (j i) k v) (fun _ _ => q.unit _ _ _)

end FiniteReport

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Forward
end
