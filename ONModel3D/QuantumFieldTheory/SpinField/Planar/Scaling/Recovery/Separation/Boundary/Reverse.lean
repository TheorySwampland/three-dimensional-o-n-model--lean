module

public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

/-! Reverse conditional expectations for the decreasing boundary information.
The common tail representative is the limsup of measurable versions.
Its measurability in each earlier space follows by dropping a finite prefix. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Separation.Boundary.Reverse

open Filter MeasureTheory
open scoped Topology InnerProductSpace

variable {Ω : Type*} {m : MeasurableSpace Ω} {ρ : Measure Ω}
    {u : ℕ → MeasurableSpace Ω}

private theorem tail {f : Ω → ℝ} (h : Antitone u)
    (hf : ∀ n, AEStronglyMeasurable[u n] f ρ) :
    AEStronglyMeasurable[⨅ n, u n] f ρ := by
  let g (n : ℕ) := (hf n).mk f
  let G (ω : Ω) := limsup (fun n => g n ω) atTop
  have hm (i : ℕ) : Measurable[u i] G := by
    have he : G = fun ω => limsup (fun n => g (max i n) ω) atTop := by
      funext ω
      apply limsup_congr
      filter_upwards [eventually_ge_atTop i] with n hn
      rw [max_eq_right hn]
    rw [he]
    exact Measurable.limsup fun n =>
      (hf (max i n)).stronglyMeasurable_mk.measurable.mono (h (le_max_left i n)) le_rfl
  have hG : Measurable[⨅ n, u n] G :=
    fun _ hE => MeasurableSpace.measurableSet_iInf.mpr fun i => hm i hE
  refine ⟨G, hG.stronglyMeasurable, ?_⟩
  filter_upwards [ae_all_iff.mpr fun n => (hf n).ae_eq_mk] with ω hω
  change f ω = limsup (fun n => g n ω) atTop
  rw [show (fun n => g n ω) = fun _ => f ω from funext fun n => (hω n).symm, limsup_const]

private theorem projection {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (U : ℕ → Submodule ℝ E)
    [∀ n, (U n).HasOrthogonalProjection] (V : Submodule ℝ E) [V.HasOrthogonalProjection]
    (hu : Antitone U) (hv : (⨅ n, U n) = V) (x : E) :
    Tendsto (fun n => (U n).starProjection x) atTop (𝓝 (V.starProjection x)) := by
  let W (n : ℕ) := (U n)ᗮ
  have hm : Monotone W := fun _ _ h => Submodule.orthogonal_le (hu h)
  have he : (⨆ n, W n).topologicalClosure = Vᗮ := by
    rw [← Submodule.orthogonal_orthogonal_eq_closure, ← Submodule.iInf_orthogonal]
    simp only [W, Submodule.orthogonal_orthogonal, hv]
  have hp : (⨆ n, W n).topologicalClosure.starProjection = Vᗮ.starProjection := by
    congr 1
  have ht := (Submodule.starProjection_tendsto_closure_iSup W hm x).const_sub x
  rw [hp] at ht
  simpa only [W, Submodule.starProjection_orthogonal_val, sub_sub_cancel] using ht

private theorem condition (h : Antitone u) (hu : ∀ n, u n ≤ m) (f : Lp ℝ 2 ρ) :
    Tendsto (fun n => (condExpL2 ℝ ℝ (hu n) f : Lp ℝ 2 ρ))
      atTop (𝓝 (condExpL2 ℝ ℝ (iInf_le_of_le 0 (hu 0) : (⨅ n, u n) ≤ m) f : Lp ℝ 2 ρ)) := by
  let U (n : ℕ) := lpMeas ℝ ℝ (u n) 2 ρ
  let V := lpMeas ℝ ℝ (⨅ n, u n) 2 ρ
  have hU : Antitone U := by
    intro a b hab g hg
    exact mem_lpMeas_iff_aestronglyMeasurable.mpr
      ((mem_lpMeas_iff_aestronglyMeasurable.mp hg).mono (h hab))
  have hV : (⨅ n, U n) = V := by
    apply le_antisymm
    · intro g hg
      exact mem_lpMeas_iff_aestronglyMeasurable.mpr (tail h fun n =>
        mem_lpMeas_iff_aestronglyMeasurable.mp ((iInf_le U n) hg))
    · exact le_iInf fun n g hg => mem_lpMeas_iff_aestronglyMeasurable.mpr
        ((mem_lpMeas_iff_aestronglyMeasurable.mp hg).mono (iInf_le u n))
  have hu' (n : ℕ) : (U n).HasOrthogonalProjection := by
    have : Fact (u n ≤ m) := ⟨hu n⟩
    unfold U
    infer_instance
  have hv' : V.HasOrthogonalProjection := by
    have : Fact ((⨅ n, u n) ≤ m) := ⟨iInf_le_of_le 0 (hu 0)⟩
    unfold V
    infer_instance
  exact projection U V hU hV f

/-- Mean-square convergence to the conditional expectation on the raw intersection. -/
theorem square [IsProbabilityMeasure ρ] {F : Ω → ℝ}
    (h : Antitone u) (hu : ∀ n, u n ≤ m) (hF : MemLp F 2 ρ) :
    Tendsto (fun n => ∫ ω, ((ρ[F | u n]) ω - (ρ[F | ⨅ n, u n]) ω) ^ 2 ∂ρ)
      atTop (𝓝 0) := by
  have hi : (⨅ n, u n) ≤ m := iInf_le_of_le 0 (hu 0)
  let x (n : ℕ) : Lp ℝ 2 ρ := condExpL2 ℝ ℝ (hu n) (hF.toLp F)
  let y : Lp ℝ 2 ρ := condExpL2 ℝ ℝ hi (hF.toLp F)
  have ht : Tendsto x atTop (𝓝 y) := condition h hu _
  have hl := (tendsto_iff_norm_sub_tendsto_zero.mp ht).pow 2
  rw [zero_pow (by decide : 2 ≠ 0)] at hl
  refine hl.congr fun n => ?_
  have hx : ⇑(x n) =ᵐ[ρ] ρ[F | u n] := hF.condExpL2_ae_eq_condExp (𝕜 := ℝ) (hu n)
  have hy : ⇑y =ᵐ[ρ] ρ[F | ⨅ n, u n] := hF.condExpL2_ae_eq_condExp (𝕜 := ℝ) hi
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_sub (x n) y, hx, hy] with ω he he₁ he₂
  simp only [he, Pi.sub_apply, he₁, he₂, Real.inner_apply, sq]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Separation.Boundary.Reverse
