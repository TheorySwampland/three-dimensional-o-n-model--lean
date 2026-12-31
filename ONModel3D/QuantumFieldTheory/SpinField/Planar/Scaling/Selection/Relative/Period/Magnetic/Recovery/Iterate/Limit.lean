module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Iterate.Coefficient
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Apply

/-! Every finite stationary jet of an analytic observation converges
in vector norm. In particular this applies to operator-valued tests. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Iterate

open UniqueCFT.Rigidity.Arc (Jet RealJet QuotientRing read_box)
open Magnetic.Germ (formal specialize specialize_tail)
open Filter MvPowerSeries Finset
open scoped Topology

variable {ι E Y : Type} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    {F : ι → MvPowerSeries ι ℝ} {n M : ℕ} (hn : n ≤ M)
    (ψ : QuotientRing ι F M →ₐ[ℝ] RealJet n)
local notation "Z" => (ι → ℝ)

def weight (j : Index n) (d : ι →₀ ℕ) : ℝ :=
  component j (∏ i, specialize ψ (X i)^d i)

theorem finite {u : Z → Y} (hu : AnalyticAt ℝ u 0)
    {v : (ι →₀ ℕ) → Y} (hv : ∀ d, Reads d u (v d)) (j : Index n) :
    expand hn ψ u j = ∑ d ∈ Jet.box ι M, weight ψ j d • v d := by
  apply sub_eq_zero.mp
  refine separate _ fun f => ?_
  rw [map_sub,sub_eq_zero,expand_apply hn ψ hu]
  change component j (specialize ψ (formal (f ∘ u))) = _
  rw [read_box _ (specialize_tail ψ),map_sum,map_sum]
  refine sum_congr rfl fun d _ => ?_
  rw [← Algebra.smul_def,map_smul,hv d f,map_smul,smul_eq_mul,smul_eq_mul,mul_comm]
  rfl

variable {f : (ι → ℝ) × E → E} {x : ℕ → (ι → ℝ) → E} {a : (ι → ℝ) → E}

theorem Orbit.observe (h : Orbit f x a) {H : Z × E → Y}
    (hk : ∀ k, AnalyticAt ℝ H (0,x k 0)) (ha : AnalyticAt ℝ H (0,a 0)) :
    Tendsto (fun k => expand hn ψ (series (x k) H)) atTop (𝓝 (expand hn ψ (series a H))) := by
  choose y b hy hb ht using fun d : ι →₀ ℕ => converges Y d E f x a h H hk ha
  refine tendsto_pi_nhds.mpr fun j => ?_
  have he (k) := finite hn ψ (series_analytic (h.orbit k) (hk k))
    (v := fun d => y d k) (fun d => hy d k) j
  simp only [he,finite hn ψ (series_analytic h.branch ha) hb]
  exact tendsto_finsetSum _ fun d _ => (ht d).const_smul _

theorem Orbit.expand_limit (h : Orbit f x a) :
    Tendsto (fun k => expand hn ψ (x k)) atTop (𝓝 (expand hn ψ a)) :=
  h.observe hn ψ (H := Prod.snd) (fun _ => analyticAt_snd) analyticAt_snd

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Iterate
end
