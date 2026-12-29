module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Ultra.Holomorphic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Tactic.Linarith

/-! Positive imaginary times determine the entire open upper half-plane evolution. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Crossing

open Filter Set Metric Complex Light.Ultra
open scoped Topology

variable {ι : Type*} {E : ι → Type*} [∀ i, NormedAddCommGroup (E i)]
  [∀ i, InnerProductSpace ℂ (E i)] [∀ i, CompleteSpace (E i)]

theorem evolution_holomorphic (D : Flow E) (V : Ultrafilter ι) {n : ι → ℕ}
    (hn : Tendsto n V atTop) (x y : Space V E) :
    DifferentiableOn ℂ (fun z => inner ℂ x (D.evolution V z y)) {z : ℂ | 0 < z.im} := by
  let p := (D.regular V).orthogonalProjectionOnto
  apply (D.holomorphic V hn (p x) (p y)).congr
  intro z hz
  have hz' : 0 < z.im := hz
  change inner ℂ x (D.evolution V z y) = inner ℂ (p x).val (D.dynamics V z (p y)).val
  rw [D.dynamics_apply V hz'.le]
  change inner ℂ x (D.evolution V z y) =
    inner ℂ ((D.regular V).starProjection x) (D.evolution V z ((D.regular V).starProjection y))
  rw [D.evolution_project V hz',Submodule.inner_starProjection_left_eq_right,D.starProjection_fix V hz']

theorem evolution_eq_of_heat (D D' : Flow E) (V : Ultrafilter ι) {n : ι → ℕ}
    (hn : Tendsto n V atTop)
    (hheat : ∀ s : ℝ, 0 < s → D.evolution V ((s : ℂ)*I) = D'.evolution V ((s : ℂ)*I))
    (z : ℂ) (hz : 0 < z.im) : D.evolution V z = D'.evolution V z := by
  apply ContinuousLinearMap.ext
  intro y
  apply ext_inner_left ℂ
  intro x
  let S : Set ℂ := {w : ℂ | 0 < w.im}
  let f (w : ℂ) := inner ℂ x (D.evolution V w y)
  let g (w : ℂ) := inner ℂ x (D'.evolution V w y)
  have ho : IsOpen S := isOpen_lt continuous_const continuous_im
  have hc : IsPreconnected S := (convex_halfSpace_gt Complex.imLm.isLinear 0).isPreconnected
  have hf : AnalyticOnNhd ℂ f S := (evolution_holomorphic D V hn x y).analyticOnNhd ho
  have hg : AnalyticOnNhd ℂ g S := (evolution_holomorphic D' V hn x y).analyticOnNhd ho
  have hI : I ∈ S := by simp [S]
  have hlimit : I ∈ closure ({w | f w = g w} \ {I}) := by
    apply Metric.mem_closure_iff.mpr
    intro ε hε
    let q : ℂ := (ε/2 : ℝ)*I
    refine ⟨I+q,⟨?_,?_⟩,?_⟩
    · have he : I+q = ((1+ε/2 : ℝ) : ℂ)*I := by simp [q,ofReal_add,add_mul]
      change f (I+q) = g (I+q)
      rw [he]
      exact congrArg (fun L : Space V E →L[ℂ] Space V E => inner ℂ x (L y))
        (hheat _ (by positivity))
    · intro hw
      have h := congrArg Complex.im (mem_singleton_iff.mp hw)
      have hq : (I+q).im = 1+ε/2 := by simp [q]
      rw [hq,I_im] at h
      linarith only [h,hε]
    · rw [dist_comm,dist_eq_norm,add_sub_cancel_left]
      change ‖(ε/2 : ℝ)*I‖ < ε
      rw [norm_mul,norm_I,mul_one,norm_real,Real.norm_eq_abs,abs_of_pos (half_pos hε)]
      exact half_lt_self hε
  exact (hf.eqOn_of_preconnected_of_mem_closure hg hc hI hlimit) (show z ∈ S from hz)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Crossing
end
