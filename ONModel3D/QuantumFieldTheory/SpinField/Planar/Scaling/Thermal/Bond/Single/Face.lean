module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Germ

/-! Recover the finite annulus observations from one continuum
vector and its two macroscopic translates. The exterior dipole is
tested only for its sign in the continuum. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single

open Critical Critical.Interaction Filter MeasureTheory
open NonGaussian (betaChi)
open NonGaussian.Pairing (integrableWords_of_limit)
open Collision (HasProducts)
open QFTInfra.Foundation
open scoped InnerProductSpace Topology BoundedContinuousFunction

variable {ν : State} {S : LatticeFamily} {f : RealTest} {Q : FieldLaw 2}
    {hS : IsRawField S} {u : ℕ → ℕ} {hu : ∀ i, 0 < u i} {a ε : ℝ}

variable {T : Template} {Δ k : ℝ} {v : Magnetic Q}

theorem Approx.of_tendsto {x : ℕ → ℕ → ℝ} {y : ℕ → ℝ} {a : ℝ}
    (h : Tendsto y atTop (𝓝 a)) (hl : ∀ m, Tendsto (x m) atTop (𝓝 (y m))) :
    Approx x a := by
  intro ε hε
  filter_upwards [Metric.tendsto_nhds.mp h ε hε] with m hm
  rw [Real.dist_eq] at hm
  exact (((hl m).sub_const a).abs.eventually_lt_const hm).frequently

def Face (hs : Scales Q Δ) (hQ : HasProducts Q) (v : Magnetic Q) (k : ℝ) : Prop :=
  Germ 1 v ∧ ‖v‖ = 1 ∧ ⟪v,action hs ⟨2,zero_lt_two⟩ v⟫_ℝ = k ∧
    (∀ hi : Invariant Q, ⟪v,motion hi v⟫_ℝ = k^4) ∧
    ∃ H : Infrared.Dipole, H.Admissible ∧ H.Outside ∧ 0 < ⟪v,dipole H hQ⟫_ℝ

theorem Face.reading {hs : Scales Q Δ} {hQ : HasProducts Q}
    (hv : Face hs hQ v k) (hν : IsFreeBoundaryState betaChi ν)
    (h : Uniqueness.Realizes ν S f u Q)
    (hl : Tendsto (fun m => probe Q (T.outer m)) atTop (𝓝 v))
    (hm : Tendsto (fun m => ⟪probe Q (T.inner m),probe Q (T.outer m)⟫_ℝ) atTop (𝓝 1)) :
    Reading h hS T Δ k := by
  obtain ⟨_,hn,ha,hc,H,hH,ho,hp⟩ := hv
  have hr (F : Test) := strong_read hS f h.pos ν Q F
  have he := h.limit.1
  refine ⟨?_,.of_tendsto hm fun m => (hr (T.inner m)).inner he (hr (T.outer m)),?_,?_,?_⟩
  · refine Approx.of_tendsto ?_ fun m => tendsto_read_sq ν hS f he (T.outer m)
    simpa only [hn,one_pow] using hl.norm.pow 2
  · have hu := hl.inner (𝕜 := ℝ) (((action hs ⟨2,zero_lt_two⟩).continuous.tendsto v).comp hl)
    simp only [Function.comp_def,action_probe,ha] at hu
    exact Approx.of_tendsto hu fun m =>
      (hr (T.outer m)).inner he (hr (resize Δ ⟨2,zero_lt_two⟩ (T.outer m)))
  · have hi := invariant hν hS he
    have hu := hl.inner (𝕜 := ℝ) (((motion hi).continuous.tendsto v).comp hl)
    simp only [Function.comp_def,motion_probe,hc] at hu
    exact Approx.of_tendsto hu fun m => (hr (T.outer m)).inner he (hr (across (T.outer m)))
  refine ⟨H,hH,ho,_,half_pos hp,?_⟩
  have hy := hl.inner (𝕜 := ℝ) (tendsto_const_nhds (x := dipole H hQ))
  filter_upwards [hy.eventually_const_lt (half_lt_self hp)] with m h₂
  exact (((hr (T.outer m)).inner he (strong_pair hS H h.limit)).eventually_const_lt h₂).frequently.mono
    fun _ hj => hj.le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single
end
