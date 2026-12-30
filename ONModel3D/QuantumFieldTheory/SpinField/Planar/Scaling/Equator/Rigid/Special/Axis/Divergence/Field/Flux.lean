module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence.Field.Ward
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence.Field.Closed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence.Radial.Primitive

/-! The divergence of the limit stress is a closed one-form on the physical
space. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence.Field

open Critical NonGaussian MeasureTheory Filter QFTInfra.Foundation
open Recovery.Plane (Realization future)
open Equator.Loop.Time
open Light.Plane (nested_le)
open Radial (Plane upper)
open Stress StatisticalMechanics.PhaseDiagram
open Stress.Fixed.Construction Stress.Fixed.Construction.Mesh
open Stress.Fixed.Construction.Response (mesh)
open Selection.Network.Eliminate.Origin.Cap.Traction (Moves)
open scoped Topology ContDiff

theorem point_time (q : ℝ × Plane) (s : ℝ) : point (q.1+s,q.2) = point q + s • Pi.single 0 1 := by
  funext i
  rw [Pi.add_apply]
  fin_cases i <;> simp [point]

theorem point_side (q : ℝ × Plane) (i : Fin 2) (s : ℝ) :
    point (q.1,q.2+EuclideanSpace.single i s) =
      point q + s • Pi.single (Equiv.swap (1 : Fin 3) 2 i.succ) 1 := by
  have h₂ : Equiv.swap (1 : Fin 3) 2 (Fin.succ 0) = 2 := by decide
  have h₃ : Equiv.swap (1 : Fin 3) 2 (Fin.succ 1) = 1 := by decide
  funext l
  rw [Pi.add_apply]
  fin_cases i
  · change _ = _ + (s • (Pi.single (Equiv.swap (1 : Fin 3) 2 (Fin.succ 0)) 1 : Point 2)) l
    rw [h₂]
    fin_cases l <;> simp [point]
  · change _ = _ + (s • (Pi.single (Equiv.swap (1 : Fin 3) 2 (Fin.succ 1)) 1 : Point 2)) l
    rw [h₃]
    fin_cases l <;> simp [point]

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {t : ℕ → ℝ} {U : Ultrafilter ℕ} {V : Ultrafilter (ℕ × ℕ)}
    {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {Q : FieldLaw 2} {π : ℕ → Ξ → SpinConfiguration 2} {G : Ξ → Field 2}
    {S : LatticeFamily} {z : Spacing → Spacing} {a : ℕ → Spacing}
    (r : Realization ρ ν.toMeasure Q π G (fun n => Recovery.Strong.Mesh.field S z (a n)))
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (ha : Vanishing a) (hl : Tendsto (fun n => law ν S z (a n)) atTop (𝓝 Q))
    (hn : Q.toMeasure ≠ Measure.dirac (0 : Field 2))
    (hu : (U : Filter ℕ) ≤ atTop) (hV : (V : Filter (ℕ × ℕ)) ≤ atTop.curry atTop)
    (ht : Tendsto t atTop atTop) (he : ∀ n, (a n).val = (Real.exp (t n))⁻¹)

variable {p : RealTest} {n : ℕ → ℕ} {W : Grid.Window} {Y : Grid.Marks} {k : ℕ} {hk : 1 ≤ (k:ℝ)}
    {A η d B : ℝ}

theorem stress_symm (x : Point 2) (i j : Fin 3) :
    stress r hν hS ha hl hn hu (nested_le U hV) ht he W Y k hk A x i j =
      stress r hν hS ha hl hn hu (nested_le U hV) ht he W Y k hk A x j i := by
  unfold stress wave
  simp only [entry_symm W Y k hk _ x i j]

theorem stress_smooth (K : Comparison ν W Y k hk A η d B) (hp : p ≠ 0) (hn' : Tendsto n atTop atTop)
    (hl' : Tendsto (fun i => law ν S (probeUnit ν S p) (mesh (n i))) atTop (𝓝 Q))
    (hQ : Q ∈ clusterLaws ν S p) (i j : Fin 3) :
    ContDiffOn ℝ ∞ (fun x => stress r hν hS ha hl hn hu (nested_le U hV) ht he W Y k hk A x i j) future := by
  have h := (stress_orbit r hν hS ha hl hn hu hV ht he K hp hn' hl' hQ i j).smooth
    (time_clock hν hV (ht.mono_left hu)) (shifts hν hV (ht.mono_left hu))
  refine (h.comp unpoint_smooth.contDiffOn fun x hx => hx).congr fun x _ => ?_
  simp only [Function.comp_apply,point_unpoint]

theorem flux_closed (K : Comparison ν W Y k hk A η d B) (hp : p ≠ 0) (hn' : Tendsto n atTop atTop)
    (hl' : Tendsto (fun i => law ν S (probeUnit ν S p) (mesh (n i))) atTop (𝓝 Q))
    (hQ : Q ∈ clusterLaws ν S p) {α κ : ℝ} (hg : 4 ≤ (k:ℝ)) (hq : Parameters α κ) (hA : 1 < A)
    (hM : Moves hν W Y k α κ A) (i : Fin 2) (q : ℝ × Plane) (hq' : q ∈ upper) : ∃ v,
    HasDerivAt (fun s : ℝ => flux r hν hS ha hl hn hu hV ht he W Y k hk A i.succ (q.1+s,q.2)) v 0 ∧
    HasDerivAt (fun s : ℝ => flux r hν hS ha hl hn hu hV ht he W Y k hk A 0
      (q.1,q.2+EuclideanSpace.single i s)) v 0 := by
  let T := stress r hν hS ha hl hn hu (nested_le U hV) ht he W Y k hk A
  let b := Equiv.swap (1 : Fin 3) 2 i.succ
  have hx : point q ∈ future := hq'
  have h₀ : Equiv.swap (1 : Fin 3) 2 0 = 0 := by decide
  have hdiff (j : Fin 3) : DifferentiableAt ℝ
      (fun x => divergence T x (Pi.single (Equiv.swap 1 2 j) 1)) (point q) := by
    have h := (flux_orbit r hν hS ha hl hn hu hV ht he K hp hn' hl' hQ j).smooth
      (time_clock hν hV (ht.mono_left hu)) (shifts hν hV (ht.mono_left hu))
    have h₁ := (h.contDiffAt (Radial.upper_open.mem_nhds (show unpoint (point q) ∈ upper from hq'))).comp
      (point q) unpoint_smooth.contDiffAt
    refine (h₁.differentiableAt (by simp)).congr_of_eventuallyEq (.of_forall fun x => ?_)
    simp only [Function.comp_apply,flux,oneForm,point_unpoint]
    rfl
  have hline (j : Fin 3) (c : Fin 3) : HasDerivAt
      (fun s : ℝ => divergence T (point q + s • Pi.single c 1) (Pi.single (Equiv.swap 1 2 j) 1))
      (fderiv ℝ (fun x => divergence T x (Pi.single (Equiv.swap 1 2 j) 1)) (point q) (Pi.single c 1)) 0 :=
    (hdiff j).hasFDerivAt.hasLineDerivAt (Pi.single c 1)
  have hc := divergence_closed (T := T) (fun x i j => stress_symm r hν hS ha hl hn hu hV ht he x i j)
    (stress_smooth r hν hS ha hl hn hu hV ht he K hp hn' hl' hQ)
    (fun P hP hPf => stress_ward r hν hS ha hl hn hu hV ht he K hp hn' hl' hQ hg hq hA hM hP hPf) hx b 0
  refine ⟨_,(hline i.succ 0).congr_of_eventuallyEq (.of_forall fun s => ?_),?_⟩
  · exact congrArg (fun x => divergence T x (Pi.single b 1)) (point_time q s)
  · have h := hline 0 b
    rw [h₀,← hc] at h
    refine h.congr_of_eventuallyEq (.of_forall fun s => ?_)
    change divergence T (point (q.1,q.2+EuclideanSpace.single i s)) (Pi.single (Equiv.swap 1 2 0) 1) = _
    rw [h₀,point_side]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence.Field
end
