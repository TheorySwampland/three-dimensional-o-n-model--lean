module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence.Field.Spherical
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence.Field.Reflect
import Mathlib.Tactic.Linarith

/-! The report vectors depend continuously on the point, and their pairing with
a future functional is a pairing of the reflected entry. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence.Field

open Critical NonGaussian MeasureTheory Filter QFTInfra.Foundation
open Recovery.Plane (Realization mirror_preserving)
open Equator.Loop.Time
open Light.Plane (nested_le)
open Slice
open Local (cool)
open Radial (Orbit upper Plane)
open Stress StatisticalMechanics.PhaseDiagram
open Stress.Fixed.Construction Stress.Fixed.Construction.Mesh
open Stress.Shear.Net (Space)
open Stress.Fixed.Construction.Response (mesh)
open scoped Topology Matrix ComplexInnerProductSpace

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

theorem wave_orbit (K : Comparison ν W Y k hk A η d B) (hp : p ≠ 0) (hn' : Tendsto n atTop atTop)
    (hl' : Tendsto (fun i => law ν S (probeUnit ν S p) (mesh (n i))) atTop (𝓝 Q))
    (hQ : Q ∈ clusterLaws ν S p) {τ : ℝ} (hτ : 0 < τ) (hτ₁ : τ ≤ 1) {ε : Spacing} (hε : ε.val^η ≤ d*τ)
    (i j : Fin 3) :
    Orbit (Light.Plane.time hν (nested_le U hV) (ht.mono_left hu)) (plane hν hV (ht.mono_left hu))
      (fun q => wave r hν hS ha hl hn hu (nested_le U hV) ht he W Y k hk A ε (point (q.1+τ,q.2)) i j) where
  moves q hq s hs y := by
    have hq' : 0 < q.1 := hq
    let x := point (q.1+τ,q.2)
    have hx : τ ≤ x 0 := by
      change τ ≤ q.1+τ
      linarith only [hq']
    obtain ⟨hM,_⟩ := K.fine τ hτ hτ₁ ε.val ε.property hε
    have hc := entry_covariant hν hS hp hn' hl' hQ W Y k hk hM ε
    have h₃ : wave r hν hS ha hl hn hu (nested_le U hV) ht he W Y k hk A ε (Pi.single 0 s + x) i j =
        cool (Light.Plane.time hν (nested_le U hV) (ht.mono_left hu)) s
          (wave r hν hS ha hl hn hu (nested_le U hV) ht he W Y k hk A ε x i j) := by
      rcases hs.eq_or_lt with h | h
      · subst h
        rw [Pi.single_zero,zero_add,cool,Complex.ofReal_zero,zero_mul,Light.Plane.time_zero]
        rfl
      · rw [wave_time r hν hS ha hl hn hu (nested_le U hV) ht he K hp hn' hl' hQ hτ hτ₁ hx hε i j h,
          cool,mul_comm]
    have h₄ := place_plane r hν hS ha hl hn hu hV ht he y
      (entry Q W Y k hk (depth A ε.val) ε (Pi.single 0 s + x) i j)
    rw [hc.move] at h₄
    have hp : point (q.1+s+τ,q.2+y) = spatial y + (Pi.single 0 s + x) := by
      rw [add_right_comm]
      exact point_move (q.1+τ,q.2) s y
    dsimp only
    rw [hp]
    exact h₄.trans (congrArg (plane hν hV (ht.mono_left hu) y) h₃)

theorem wave_continuous (K : Comparison ν W Y k hk A η d B) (hp : p ≠ 0) (hn' : Tendsto n atTop atTop)
    (hl' : Tendsto (fun i => law ν S (probeUnit ν S p) (mesh (n i))) atTop (𝓝 Q))
    (hQ : Q ∈ clusterLaws ν S p) {τ : ℝ} (hτ : 0 < τ) (hτ₁ : τ ≤ 1) {ε : Spacing} (hε : ε.val^η ≤ d*τ)
    (i j : Fin 3) : ContinuousOn (fun x => wave r hν hS ha hl hn hu (nested_le U hV) ht he W Y k hk A ε x i j)
      {x | τ < x 0} := by
  have h := ((wave_orbit r hν hS ha hl hn hu hV ht he K hp hn' hl' hQ hτ hτ₁ hε i j).smooth
    (time_clock hν hV (ht.mono_left hu)) (shifts hν hV (ht.mono_left hu))).continuousOn
  have hc : Continuous fun x : Point 2 => ((unpoint x).1-τ,(unpoint x).2) :=
    ((continuous_fst.comp unpoint_smooth.continuous).sub continuous_const).prodMk
      (continuous_snd.comp unpoint_smooth.continuous)
  refine (h.comp hc.continuousOn fun x hx => ?_).congr fun x _ => ?_
  · exact show 0 < x 0 - τ from sub_pos.mpr hx
  · have he : point ((unpoint x).1-τ+τ,(unpoint x).2) = x := by rw [sub_add_cancel]; exact point_unpoint x
    simp only [Function.comp_apply,he]

/-- The pairing of a report vector with a future functional. -/
theorem wave_word (K : Comparison ν W Y k hk A η d B) (hp : p ≠ 0) (hn' : Tendsto n atTop atTop)
    (hl' : Tendsto (fun i => law ν S (probeUnit ν S p) (mesh (n i))) atTop (𝓝 Q))
    (hQ : Q ∈ clusterLaws ν S p) {τ : ℝ} (hτ : 0 < τ) (hτ₁ : τ ≤ 1) {ε : Spacing} (hε : ε.val^η ≤ d*τ)
    {x : Point 2} (hx : τ ≤ x 0) (i j : Fin 3) {X : Space Q}
    (hX : complexify Q X ∈ Recovery.Plane.futureSpace Q) :
    ⟪wave r hν hS ha hl hn hu (nested_le U hV) ht he W Y k hk A ε x i j,
      place r hν hS ha hl hn hu (nested_le U hV) ht he X⟫ =
      ((timeSign i * timeSign j * ∫ ω, entry Q W Y k hk (depth A ε.val) ε (timeFlip *ᵥ x) i j ω * X ω
        ∂Q.toMeasure : ℝ) : ℂ) := by
  obtain ⟨hM,_⟩ := K.fine τ hτ hτ₁ ε.val ε.property hε
  have hc := entry_covariant hν hS hp hn' hl' hQ W Y k hk hM ε
  rw [wave,place_inner r hν hS ha hl hn hu (nested_le U hV) ht he
    (entry_future hν hS K hp hn' hl' hQ hτ hτ₁ hx hε i j) hX,hc.flip,real_inner_smul_left,L2.inner_def]
  simp only [Real.inner_apply]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence.Field
end
