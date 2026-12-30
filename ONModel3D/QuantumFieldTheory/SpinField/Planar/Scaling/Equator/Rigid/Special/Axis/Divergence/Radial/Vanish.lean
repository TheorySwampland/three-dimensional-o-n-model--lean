module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence.Radial.Source
import Mathlib.Tactic.Module

/-! A real linear map whose values on the lifted components of the tensor tend
to zero kills the local vectors of the divergence. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence.Radial

open MeasureTheory Set Filter
open Turn (Event)
open Probe (Clock)
open Local (spread times lift)
open Critical.Rotation (EnergyPoint)
open NonGaussian.Harmonic.Spectrum (Law)
open scoped Topology ContDiff

variable {σ : Measure EnergyPoint} {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] {C : ℂ → E →L[ℂ] E} {Ω : E}
    {V : Plane → E →L[ℂ] E} {w : Fin 3 → ℝ × Plane → E} {T : Fin 3 → Fin 3 → ℝ × Plane → E}
    {P : QFTInfra.Foundation.Point 2 → ℝ}

/-- The lift of a test at one imaginary time. -/
@[expose] def raised (C : ℂ → E →L[ℂ] E) (V : Plane → E →L[ℂ] E) (φ : Event → ℝ) (m : ℝ → ℕ) (b : ℝ) :
    E →L[ℂ] E := lift (fun j => spread (translate C V) (times φ j)) (m b) b

omit [CompleteSpace E] in
theorem raised_apply (φ : Event → ℝ) (m : ℝ → ℕ) (b : ℝ) (x : E) : raised C V φ m b x =
    ∑ j ∈ Finset.range (m b+1), ((Complex.I*b)^j / (j.factorial:ℂ)) • spread (translate C V) (times φ j) x := by
  rw [raised,lift,sum_apply]
  rfl

theorem Source.raised_identity (hs : Source C V w T) (hw : Form C V w) (h : Clock C Ω) (hV : Shifts C V)
    {b : ℝ} (hb : 0 < b) {φ : Event → ℝ} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (e : Event)
    (m : ℝ → ℕ) : raised C V (Divergence.along e φ) m b (primitive w (b,0)) =
      e.1 • raised C V (Divergence.along (direction 0) φ) m b (real T 0 0 (b,0)) +
      ∑ i : Fin 2, e.1 • raised C V (Divergence.along (direction i.succ) φ) m b (real T i.succ 0 (b,0)) -
      ∑ j : Fin 2, e.2 j • raised C V (Divergence.along (direction 0) φ) m b (real T 0 j.succ (b,0)) +
      ∑ j : Fin 2, ∑ i : Fin 2, e.2 j • raised C V (Divergence.along (direction i.succ) φ) m b
        (real T i.succ j.succ (b,0)) := by
  simp only [raised_apply,Fin.sum_univ_two,Finset.smul_sum,← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [times_along hφ]
  rw [hs.identity hw h hV hb (Local.times_smooth hφ j) (Local.times_compact hc j) e]
  simp only [Fin.sum_univ_two]
  module

/-- A real linear map which kills the lifted components in the limit kills
the local vectors of the divergence. -/
theorem Source.vanish [SFinite σ] (hs : Source C V w T) (hw : Form C V w) (h : Clock C Ω) (hV : Shifts C V)
    (hσ : Law P σ) (J : Lp ℂ 2 σ →ₗᵢ[ℂ] E)
    (hJ : ∀ z : Embedding.Site, J (Embedding.packet hσ z) = primitive w (z.1.val,z.2))
    {φ : Event → ℝ} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (e : Event) {v : Lp ℂ 2 σ}
    (hv : ⇑v =ᵐ[σ] transform (Divergence.along e φ)) (m : ℝ → ℕ) (Φ : E →L[ℝ] F) {l : Filter ℝ} [l.NeBot]
    (hl : l ≤ 𝓝[>] 0)
    (h₀ : ∀ i j, Tendsto (fun b => Φ (raised C V (Divergence.along (direction i) φ) m b (real T i j (b,0)))) l (𝓝 0)) :
    Φ (J v) = 0 := by
  have h₁ := (Φ.continuous.tendsto _).comp ((lifts_limit hw h hV hσ J hJ (along_smooth hφ e)
    (along_compact hc e) hv m).mono_left hl)
  refine tendsto_nhds_unique h₁ ?_
  have h₂ : Tendsto (fun b => e.1 • Φ (raised C V (Divergence.along (direction 0) φ) m b (real T 0 0 (b,0))) +
      ∑ i : Fin 2, e.1 • Φ (raised C V (Divergence.along (direction i.succ) φ) m b (real T i.succ 0 (b,0))) -
      ∑ j : Fin 2, e.2 j • Φ (raised C V (Divergence.along (direction 0) φ) m b (real T 0 j.succ (b,0))) +
      ∑ j : Fin 2, ∑ i : Fin 2, e.2 j • Φ (raised C V (Divergence.along (direction i.succ) φ) m b
        (real T i.succ j.succ (b,0)))) l (𝓝 (e.1 • 0 + ∑ _i : Fin 2, e.1 • 0 - ∑ j : Fin 2, e.2 j • 0 +
          ∑ j : Fin 2, ∑ _i : Fin 2, e.2 j • 0)) :=
    ((((h₀ 0 0).const_smul _).add (tendsto_finsetSum _ fun i _ => (h₀ i.succ 0).const_smul _)).sub
      (tendsto_finsetSum _ fun j _ => (h₀ 0 j.succ).const_smul _)).add
      (tendsto_finsetSum _ fun j _ => tendsto_finsetSum _ fun i _ => (h₀ i.succ j.succ).const_smul _)
  simp only [smul_zero,Finset.sum_const_zero,add_zero,sub_zero] at h₂
  refine h₂.congr' ?_
  filter_upwards [hl self_mem_nhdsWithin] with b hb
  have h₃ := congrArg Φ (hs.raised_identity hw h hV hb hφ hc e m)
  simp only [map_add,map_sub,map_sum,map_smul] at h₃
  exact h₃.symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence.Radial
end
