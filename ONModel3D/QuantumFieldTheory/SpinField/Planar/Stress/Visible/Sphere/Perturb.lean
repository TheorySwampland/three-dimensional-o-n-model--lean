module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Sphere.Bound

/-! Move the inner points slightly in a transverse direction. A finite
family then avoids the pole ray simultaneously. Continuity of the
separated reading and of each radial state removes the perturbation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Sphere

open Critical Filter MeasureTheory QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open Insertion.Radial
open scoped Topology InnerProductSpace ContDiff

open Stress.Geometry

variable {ρ Δ p : ℝ} {K : Kernel 2} {G : ScalarStressKernel 2 (Fin 2)}
    {c : Part} {a : Word} {m : ℕ}

/-- The shift is applied in the inner chart, before inverting to the
physical exterior word. -/
def transverse (a : Word) (t : ℝ) : Config 2 a.length :=
  fun i => a.point i + t • axis 1

@[simp] theorem transverse_zero (a : Word) : transverse a 0 = a.point := by
  funext i
  simp [transverse]

theorem transverse_limit (a : Word) :
    Tendsto (transverse a) (𝓝[>] 0) (𝓝 a.point) := by
  have hc : Continuous (transverse a) := continuous_pi fun i =>
    continuous_const.add (continuous_id.smul continuous_const)
  simpa only [transverse_zero] using (hc.tendsto 0).mono_left nhdsWithin_le_nhds

theorem transverse_good (a : Word) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), Good (transverse a t) ∧ ∀ i, transverse a t i 1 ≠ 0 := by
  refine ((transverse_limit a).eventually a.good.eventually).and ?_
  refine eventually_all.mpr fun i => ?_
  by_cases hi : a.point i 1 = 0
  · filter_upwards [self_mem_nhdsWithin] with t ht
    have hp : 0 < t := ht
    simpa [transverse, hi, axis] using hp.ne'
  · exact ((tendsto_pi_nhds.mp (tendsto_pi_nhds.mp (transverse_limit a) i) 1)).eventually_ne hi

def shiftedVector (G : ScalarStressKernel 2 (Fin 2)) (Δ ρ : ℝ) (a : Word)
    (t : ℝ) : Space G Δ :=
  (ρ ^ (-(a.length:ℝ)*Δ) * size Δ (transverse a t)) • state G Δ a.label (transverse a t)

theorem shiftedVector_eq (G : ScalarStressKernel 2 (Fin 2)) (Δ ρ : ℝ) (a : Word)
    {t : ℝ} (ht : Good (transverse a t)) :
    shiftedVector G Δ ρ a t = radialVector G Δ ρ (ht.word a.label) := by
  rw [shiftedVector, state, dite_eq_left ht]
  rfl

theorem shiftedVector_limit (hc : G.IsConformal (fun _ => Δ)) (ρ : ℝ) (a : Word) :
    Tendsto (shiftedVector G Δ ρ a) (𝓝[>] 0) (𝓝 (radialVector G Δ ρ a)) := by
  have h₁ : ContinuousAt (size Δ (n := a.length)) a.point :=
    (scale_smooth a.good Δ Finset.univ).continuousAt
  have h₂ := (state_smooth hc a.label a.good).continuousAt
  have he : state G Δ a.label a.point = vector G Δ a := by
    rw [state, dite_eq_left a.good]
    rfl
  have hl := ((h₁.tendsto.comp (transverse_limit a)).const_mul
    (ρ ^ (-(a.length:ℝ)*Δ))).smul (h₂.tendsto.comp (transverse_limit a))
  rw [he] at hl
  exact hl

def shiftedPosition (ρ : ℝ) (a : Word) (t : ℝ) : Config 2 a.length :=
  ρ • (inversion ∘ transverse a t)

theorem shiftedPosition_limit (ρ : ℝ) (a : Word) :
    Tendsto (shiftedPosition ρ a) (𝓝[>] 0) (𝓝 (exterior ρ a)) := by
  refine tendsto_pi_nhds.mpr fun i => ?_
  have hi := (inv_continuousAt (a.nonzero i)).tendsto.comp
    (tendsto_pi_nhds.mp (transverse_limit a) i)
  exact hi.const_smul ρ

theorem shiftedTarget_limit (h : Analytic G c) (hρ : 0 < ρ) (a : Word) :
    Tendsto (fun t => Gap.target G c a.label (shiftedPosition ρ a t)) (𝓝[>] 0)
      (𝓝 (Gap.target G c a.label (exterior ρ a))) :=
  (h a.label (distinct_center hρ a)).continuousAt.tendsto.comp (shiftedPosition_limit ρ a)

theorem ClearBound.close (hc : (magneticExtension K).IsConformal (fun _ => Δ))
    (h : Analytic G c) {C : ℝ} (hρ : 0 < ρ) (hb : ClearBound K G Δ p c ρ C)
    {ι : Type} [Fintype ι] (a : ι → Word) (u : ι → ℝ) :
    |∑ i, u i * Gap.target G c (a i).label (exterior ρ (a i))| ≤
      C * ρ^(-p) * ‖∑ i, u i • radialVector (magneticExtension K) Δ ρ (a i)‖ := by
  have hL := (tendsto_finsetSum (Finset.univ : Finset ι) (fun i _ =>
    (shiftedTarget_limit h hρ (a i)).const_mul (u i))).abs
  have hR := (tendsto_finsetSum (Finset.univ : Finset ι) (fun i _ =>
    (shiftedVector_limit hc ρ (a i)).const_smul (u i))).norm.const_mul
      (C * ρ ^ (-p))
  refine le_of_tendsto_of_tendsto hL hR ?_
  filter_upwards [eventually_all.mpr (fun i => transverse_good (a i))] with t ht
  let A (i : ι) := (ht i).1.word (a i).label
  have he (i : ι) : shiftedVector (magneticExtension K) Δ ρ (a i) t =
      radialVector (magneticExtension K) Δ ρ (A i) :=
    shiftedVector_eq _ _ _ _ (ht i).1
  simp only [he]
  exact hb A u (fun i => (ht i).2)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Sphere
end
