module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence.Field.Slope
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence.Field.Derive
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The divergence of the report vectors at one width is the limit of the
increments, and it converges to the divergence of the limit stress. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence.Field

open Critical NonGaussian MeasureTheory Filter QFTInfra.Foundation
open Recovery.Plane (Realization)
open Equator.Loop.Time
open Light.Plane (nested_le)
open Radial (Plane upper Orbit)
open Pair.Physical (increment)
open Stress StatisticalMechanics.PhaseDiagram
open Stress.Fixed.Construction Stress.Fixed.Construction.Mesh
open Stress.Fixed.Construction.Response (mesh)
open scoped Topology ContDiff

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

theorem wave_differentiable (K : Comparison ν W Y k hk A η d B) (hp : p ≠ 0) (hn' : Tendsto n atTop atTop)
    (hl' : Tendsto (fun i => law ν S (probeUnit ν S p) (mesh (n i))) atTop (𝓝 Q))
    (hQ : Q ∈ clusterLaws ν S p) {τ : ℝ} (hτ : 0 < τ) (hτ₁ : τ ≤ 1) {ε : Spacing} (hε : ε.val^η ≤ d*τ)
    {x : Point 2} (hx : τ < x 0) (i j : Fin 3) : DifferentiableAt ℝ
      (fun x => wave r hν hS ha hl hn hu (nested_le U hV) ht he W Y k hk A ε x i j) x := by
  have h := (wave_orbit r hν hS ha hl hn hu hV ht he K hp hn' hl' hQ hτ hτ₁ hε i j).smooth
    (time_clock hν hV (ht.mono_left hu)) (shifts hν hV (ht.mono_left hu))
  let g (x : Point 2) : ℝ × Plane := ((unpoint x).1-τ,(unpoint x).2)
  have hg : ContDiff ℝ ∞ g := ((contDiff_fst.comp unpoint_smooth).sub contDiff_const).prodMk
    (contDiff_snd.comp unpoint_smooth)
  have h₁ := (h.contDiffAt (Radial.upper_open.mem_nhds (show g x ∈ upper from sub_pos.mpr hx))).comp x hg.contDiffAt
  refine (h₁.differentiableAt (by simp)).congr_of_eventuallyEq (.of_forall fun x => ?_)
  have he : point ((g x).1+τ,(g x).2) = x := by
    change point ((unpoint x).1-τ+τ,(unpoint x).2) = x
    rw [sub_add_cancel]
    exact point_unpoint x
  simp only [Function.comp_apply,he]

/-- The slope of the increments at one width. -/
theorem slope_norm (K : Comparison ν W Y k hk A η d B) (hp : p ≠ 0) (hn' : Tendsto n atTop atTop)
    (hl' : Tendsto (fun i => law ν S (probeUnit ν S p) (mesh (n i))) atTop (𝓝 Q))
    (hQ : Q ∈ clusterLaws ν S p) {τ ρ : ℝ} (hτ : 0 < τ) (hτ₁ : τ ≤ 1) (hρ : τ < ρ) {ε : Spacing}
    (hε : ε.val^η ≤ d*τ) (j : Fin 3) :
    Tendsto (fun h : ℝ => increment Q W Y k hk (depth A ε.val) ε ρ j h / h) (𝓝[>] 0)
      (𝓝 ‖divergence (wave r hν hS ha hl hn hu (nested_le U hV) ht he W Y k hk A ε) (Pi.single 0 ρ)
        (Pi.single (Equiv.swap 0 2 j) 1)‖) := by
  have hx : τ < (Pi.single 0 ρ : Point 2) 0 := by rwa [Pi.single_eq_same]
  have h₁ := (quotient_limit (fun i l => wave_differentiable r hν hS ha hl hn hu hV ht he K hp hn' hl' hQ
    hτ hτ₁ hε hx i l) 1 (by simp) (Pi.single (Equiv.swap 0 2 j) 1)).norm
  have h₂ : Tendsto (fun h : ℝ => -h) (𝓝[>] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · have h := (continuous_neg (G := ℝ)).tendsto 0
      rw [neg_zero] at h
      exact h.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with h hh
      exact neg_ne_zero.mpr (ne_of_gt hh)
  refine (h₁.comp h₂).congr' ?_
  have hs : ∀ᶠ h : ℝ in 𝓝[>] 0, h ≤ ρ - τ :=
    mem_nhdsWithin_of_mem_nhds (ge_mem_nhds (sub_pos.mpr hρ))
  filter_upwards [self_mem_nhdsWithin,hs] with h hh hle
  have hh' : 0 < h := hh
  rw [Function.comp_apply,increment_norm r hν hS ha hl hn hu hV ht he K hp hn' hl' hQ hτ hτ₁ hε hh'
    (by linarith only [hle]) j,norm_smul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_neg,abs_of_pos hh',
    div_eq_inv_mul]

private theorem orbit_later {C : ℂ → Light.Plane.Hilbert hν (nested_le U hV) (ht.mono_left hu) →L[ℂ]
      Light.Plane.Hilbert hν (nested_le U hV) (ht.mono_left hu)}
    {D : Plane → Light.Plane.Hilbert hν (nested_le U hV) (ht.mono_left hu) →L[ℂ]
      Light.Plane.Hilbert hν (nested_le U hV) (ht.mono_left hu)}
    {f : ℝ × Plane → Light.Plane.Hilbert hν (nested_le U hV) (ht.mono_left hu)} (hf : Orbit C D f) {τ : ℝ}
    (hτ : 0 < τ) : Orbit C D fun q => f (q.1+τ,q.2) where
  moves q hq s hs y := by
    have h := hf.moves (q.1+τ,q.2) (add_pos hq hτ) s hs y
    rwa [add_right_comm] at h

/-- The divergences of the report vectors converge. -/
theorem divergence_limit (K : Comparison ν W Y k hk A η d B) (hp : p ≠ 0) (hn' : Tendsto n atTop atTop)
    (hl' : Tendsto (fun i => law ν S (probeUnit ν S p) (mesh (n i))) atTop (𝓝 Q))
    (hQ : Q ∈ clusterLaws ν S p) {ρ : ℝ} (hρ : 0 < ρ) (v : Point 2) :
    Tendsto (fun ε => divergence (wave r hν hS ha hl hn hu (nested_le U hV) ht he W Y k hk A ε) (Pi.single 0 ρ) v)
      widths (𝓝 (divergence (stress r hν hS ha hl hn hu (nested_le U hV) ht he W Y k hk A) (Pi.single 0 ρ) v)) := by
  let F (ε : Spacing) := wave r hν hS ha hl hn hu (nested_le U hV) ht he W Y k hk A ε
  let T := stress r hν hS ha hl hn hu (nested_le U hV) ht he W Y k hk A
  let τ := min 1 (ρ/2)
  have hτ : 0 < τ := lt_min one_pos (half_pos hρ)
  have hτ₁ : τ ≤ 1 := min_le_left _ _
  have hτρ : τ < ρ := (min_le_right _ _).trans_lt (half_lt_self hρ)
  let s := (ρ-τ)/2
  have hs : 0 < s := half_pos (sub_pos.mpr hτρ)
  let c : Point 2 := Pi.single 0 τ
  let x : Point 2 := Pi.single 0 s
  have hx0 : x 0 = s := Pi.single_eq_same _ _
  have hc0 : c 0 = τ := Pi.single_eq_same _ _
  have hx : 0 < x 0 := hs.trans_eq hx0.symm
  have hsum : Pi.single 0 s + x + c = (Pi.single 0 ρ : Point 2) := by
    rw [← Pi.single_add,← Pi.single_add]
    congr 1
    unfold s
    ring
  have hxρ : τ < (Pi.single 0 ρ : Point 2) 0 := by rwa [Pi.single_eq_same]
  have hpoint (q : ℝ × Plane) : point q + c = point (q.1+τ,q.2) := by
    funext l
    rw [Pi.add_apply]
    fin_cases l <;> simp [point,c]
  choose L hL using fun a => orbit_derivative (time_clock hν hV (ht.mono_left hu)) (shifts hν hV (ht.mono_left hu)) hs a
  have hder {G : Point 2 → Light.Plane.Hilbert hν (nested_le U hV) (ht.mono_left hu)}
      (hG : Orbit (Light.Plane.time hν (nested_le U hV) (ht.mono_left hu)) (plane hν hV (ht.mono_left hu))
        fun q => G (point (q.1+τ,q.2))) (a : Fin 3) :
      fderiv ℝ G (Pi.single 0 ρ) (Pi.single a 1) = L a (G (x + c)) := by
    have h := hL a (fun x => G (x + c)) (by simpa only [hpoint] using hG) x hx
    rwa [fderiv_comp_add_right,hsum] at h
  have hTlim : Tendsto (fun ε => ∑ a, ∑ j, v j • L a (F ε (x+c) a j)) widths
      (𝓝 (∑ a, ∑ j, v j • L a (T (x+c) a j))) := by
    have hxc : 0 < (x+c) 0 := by
      rw [Pi.add_apply]
      exact add_pos hx (hτ.trans_eq hc0.symm)
    exact tendsto_finsetSum _ fun a _ => tendsto_finsetSum _ fun j _ =>
      (((L a).continuous.tendsto _).comp (stress_limit r hν hS ha hl hn hu (nested_le U hV) ht he K hp hn' hl' hQ
        hxc a j)).const_smul (v j)
  have hT : divergence T (Pi.single 0 ρ) v = ∑ a, ∑ j, v j • L a (T (x+c) a j) := by
    rw [divergence_eq fun i j => stress_differentiable r hν hS ha hl hn hu hV ht he K hp hn' hl' hQ (hτ.trans hxρ) i j]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun j _ => congrArg (v j • ·)
      (hder (orbit_later hν hu hV ht (stress_orbit r hν hS ha hl hn hu hV ht he K hp hn' hl' hQ a j) hτ) a)
  change Tendsto (fun ε => divergence (F ε) _ v) _ (𝓝 (divergence T _ v))
  rw [hT]
  refine hTlim.congr' ?_
  filter_upwards [widths_small K.rate (mul_pos K.room hτ)] with ε hε
  rw [divergence_eq fun i j => wave_differentiable r hν hS ha hl hn hu hV ht he K hp hn' hl' hQ hτ hτ₁ hε hxρ i j]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun j _ => congrArg (v j • ·)
    (hder (G := fun x => F ε x a j) (wave_orbit r hν hS ha hl hn hu hV ht he K hp hn' hl' hQ hτ hτ₁ hε a j) a).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence.Field
end
