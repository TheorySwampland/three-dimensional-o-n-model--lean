module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Sector.Basic
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Ultra.Holomorphic
public import Mathlib.Analysis.Calculus.DiffContOnCl
import Mathlib.Analysis.Complex.PhragmenLindelof
import Mathlib.Tactic.NormNum

/-! # Extension of the real-time sector to the closed upper half-plane -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Sector

open Ultra Filter Set Complex Asymptotics Bornology
open scoped Filter Topology InnerProductSpace

private theorem upper_zero {f : ℂ → ℂ}
    (hd : DifferentiableOn ℂ f {z : ℂ | 0 < z.im})
    (hc : ContinuousOn f {z : ℂ | 0 ≤ z.im}) {B : ℝ}
    (hb : ∀ z : ℂ, 0 ≤ z.im → ‖f z‖ ≤ B) (hreal : ∀ u : ℝ, f (u : ℂ) = 0)
    {z : ℂ} (hz : 0 ≤ z.im) : f z = 0 := by
  let g (w : ℂ) := f (w * I)
  let H : Set ℂ := {w : ℂ | 0 < w.re}
  have him (w : ℂ) : (w * I).im = w.re := by simp [mul_im]
  have hcl : closure H ⊆ {w : ℂ | 0 ≤ w.re} :=
    closure_minimal (fun w hw => show 0 ≤ w.re from (show 0 < w.re from hw).le)
      (isClosed_le continuous_const continuous_re)
  have hrot : DiffContOnCl ℂ g H := by
    refine ⟨hd.comp (differentiable_id.mul_const I).differentiableOn ?_,
      hc.comp (continuous_id.mul_const I).continuousOn ?_⟩
    · exact fun w hw => show 0 < (w * I).im by rw [him]; exact hw
    · exact fun w hw => show 0 ≤ (w * I).im by rw [him]; exact hcl hw
  have hg (w : ℂ) (hw : 0 ≤ w.re) : ‖g w‖ ≤ B := hb _ (by rwa [him])
  have hexp : ∃ c < (2 : ℝ), ∃ A : ℝ,
      g =O[cobounded ℂ ⊓ 𝓟 H] fun w => Real.exp (A * ‖w‖ ^ c) := by
    refine ⟨0, by norm_num, 0, IsBigO.of_bound B ?_⟩
    refine eventually_inf_principal.mpr (.of_forall fun w hw => ?_)
    simpa only [zero_mul, Real.exp_zero, norm_one, mul_one] using hg w (show 0 < w.re from hw).le
  have hre : IsBoundedUnder (· ≤ ·) atTop (fun u : ℝ => ‖g (u : ℂ)‖) :=
    isBoundedUnder_of_eventually_le
      ((eventually_ge_atTop (0 : ℝ)).mono fun u hu => hg u (by simpa using hu))
  have haxis (u : ℝ) : ‖g ((u : ℂ) * I)‖ ≤ 0 := by
    have hturn : ((u : ℂ) * I) * I = ((-u : ℝ) : ℂ) := by
      rw [mul_assoc, I_mul_I, mul_neg_one, ofReal_neg]
    dsimp only [g]
    rw [hturn, hreal, norm_zero]
  have hw : 0 ≤ (z * (-I)).re := by simpa [mul_re] using hz
  have hn := PhragmenLindelof.right_half_plane_of_bounded_on_real hrot hexp hre haxis hw
  have hturn : z * (-I) * I = z := by rw [mul_assoc, neg_mul, I_mul_I, neg_neg, mul_one]
  exact norm_le_zero_iff.mp (by simpa only [g, hturn] using hn)

/-- Bounded holomorphic functions continuous on the closed upper half-plane agree
there whenever their values agree on the real axis. -/
theorem upper_unique {f g : ℂ → ℂ}
    (hdf : DifferentiableOn ℂ f {z : ℂ | 0 < z.im})
    (hdg : DifferentiableOn ℂ g {z : ℂ | 0 < z.im})
    (hcf : ContinuousOn f {z : ℂ | 0 ≤ z.im})
    (hcg : ContinuousOn g {z : ℂ | 0 ≤ z.im}) {B C : ℝ}
    (hf : ∀ z : ℂ, 0 ≤ z.im → ‖f z‖ ≤ B) (hg : ∀ z : ℂ, 0 ≤ z.im → ‖g z‖ ≤ C)
    (hreal : ∀ u : ℝ, f (u : ℂ) = g (u : ℂ)) {z : ℂ} (hz : 0 ≤ z.im) :
    f z = g z := by
  apply sub_eq_zero.mp
  exact upper_zero (hdf.sub hdg) (hcf.sub hcg)
    (fun w hw => (norm_sub_le _ _).trans (add_le_add (hf w hw) (hg w hw)))
    (fun u => sub_eq_zero.mpr (hreal u)) hz

variable {ι : Type*} {E : ι → Type*} [∀ i, NormedAddCommGroup (E i)]
  [∀ i, InnerProductSpace ℂ (E i)] [∀ i, CompleteSpace (E i)]

/-- A closed subspace invariant under real-time dynamics is invariant under the
dynamics throughout the closed upper half-plane. -/
theorem dynamics_mem_of_real (D : Flow E) (V : Ultrafilter ι) {n : ι → ℕ}
    (hn : Tendsto n V atTop) (K : Submodule ℂ (D.regular V))
    (hK : IsClosed (K : Set (D.regular V)))
    (hreal : ∀ u : ℝ, ∀ x ∈ K, D.dynamics V (u : ℂ) x ∈ K)
    {z : ℂ} (hz : 0 ≤ z.im) {y : D.regular V} (hy : y ∈ K) :
    D.dynamics V z y ∈ K := by
  have hKK : Kᗮᗮ = K :=
    K.orthogonal_orthogonal_eq_closure.trans hK.submodule_topologicalClosure_eq
  rw [← hKK, Submodule.mem_orthogonal]
  intro x hx
  let f (w : ℂ) := ⟪x, D.dynamics V w y⟫_ℂ
  have hc : ContinuousOn f {w : ℂ | 0 ≤ w.im} :=
    (innerSL ℂ x).continuous.comp_continuousOn (D.dynamics_continuous V y)
  have hb (w : ℂ) (hw : 0 ≤ w.im) : ‖f w‖ ≤ ‖x‖ * ‖y‖ := by
    have hDy : ‖D.dynamics V w y‖ ≤ ‖y‖ :=
      ((D.dynamics V w).le_opNorm y).trans
        (mul_le_of_le_one_left (norm_nonneg _) (D.dynamics_bound V hw))
    exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hDy (norm_nonneg _))
  have hzero (u : ℝ) : f (u : ℂ) = 0 :=
    Submodule.inner_left_of_mem_orthogonal (hreal u y hy) hx
  exact upper_zero (D.holomorphic V hn x y) hc hb hzero hz

theorem heat_mem (D : Flow E) (V : Ultrafilter ι) (Ω : D.regular V)
    (S : Set (operators E)) {n : ι → ℕ} (hn : Tendsto n V atTop)
    {z : ℂ} (hz : 0 ≤ z.im) {x : D.regular V} (hx : x ∈ sector D V Ω S) :
    D.dynamics V z x ∈ sector D V Ω S :=
  dynamics_mem_of_real D V hn _ (closed D V Ω S) (fun u _ hx => time_mem D V Ω S u hx) hz hx

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Sector
end
