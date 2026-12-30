module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Side
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Plane.Commutant
import UniqueCFT.Entropy.WordKaplansky
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Locality on bounded regions of a coordinate half plane extends to the
entire half plane. Strong approximation is needed on only two vectors. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial

open Filter Set MeasureTheory StatisticalMechanics NonGaussian
open Equator.Loop.Time Light.Plane
open UniqueCFT.Entropy.PulseWord.Algebra
open UniqueCFT.Geometry.Wedge (Motion)
open scoped Topology

section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {A : ℕ → VonNeumannAlgebra E} {B : E →L[ℂ] E}

private theorem approx_eventually (h : ∀ᶠ n in atTop, B ∈ A n) : Approx A B := by
  classical
  let f (n : ℕ) := if B ∈ A n then B else 0
  have hf : f =ᶠ[atTop] fun _ => B := h.mono fun n hn => ite_eq_left hn
  refine ⟨f,‖B‖,fun n => ?_,fun n => ?_,fun v => ⟨?_,?_⟩⟩
  · unfold f
    split
    · assumption
    · exact zero_mem _
  · unfold f
    split
    · exact le_rfl
    · simp
  · exact tendsto_const_nhds.congr' (hf.mono fun n hn => congrArg (· v) hn.symm)
  · exact tendsto_const_nhds.congr' (hf.mono fun n hn => congrArg (fun x : E →L[ℂ] E => star x v) hn.symm)

private theorem sandwich_uniform {C : ℝ} (hC : 0 ≤ C) (hB : Uniform A (‖B‖ * 3) B)
    (P Q R T : E →L[ℂ] E)
    (h : ∀ n, ∀ X ∈ A n, ‖P * X * Q - R * X * T‖ ≤ C * ‖X‖) :
    ‖P * B * Q - R * B * T‖ ≤ C * ‖B‖ * 3 := by
  classical
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  let f (p : E × E) := ‖P p.1 - R p.2‖
  have hc : Continuous f := ((P.continuous.comp continuous_fst).sub (R.continuous.comp continuous_snd)).norm
  have hl : (B (Q v), B (T v)) ∈ closure {p | f p ≤ C * ‖B‖ * 3 * ‖v‖} := by
    refine Metric.mem_closure_iff.mpr fun ε hε => ?_
    obtain ⟨n,X,hX,hb,he⟩ := (hB {Q v,T v} ε hε).exists
    refine ⟨(X (Q v), X (T v)),?_,?_⟩
    · exact ContinuousLinearMap.le_of_opNorm_le _ ((h n X hX).trans
        ((mul_le_mul_of_nonneg_left hb hC).trans_eq (mul_assoc _ _ _).symm)) v
    · rw [Prod.dist_eq]
      exact max_lt (he _ (by simp)).1 (he _ (by simp)).1
  rw [(isClosed_le hc continuous_const).closure_eq] at hl
  exact hl

end

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {U : Ultrafilter ℕ}
    {V : Ultrafilter Light.Index} {t : ℕ → ℝ}
    (hν : IsFreeBoundaryState betaChi ν) (hv : (V : Filter Light.Index) ≤ Light.mesh U)
    (ht : Tendsto t U atTop)

local notation "N" => localNet hν hv ht
local notation "H" => Hilbert hν hv ht

private theorem truncate_generated (D : Set ℂ) :
    Generated (fun n : ℕ => N (D ∩ Metric.ball 0 (n:ℝ))) (N D) := by
  intro B hB Y hY
  have hm : Y ∈ (N D).commutant := by
    refine (localNet_commutant hν hv ht).mpr fun P X hP hX => hY _ (approx_eventually ?_)
    obtain ⟨a,b,hd,hp⟩ := hP
    obtain ⟨r,hr⟩ := (compact_rectangle a b).isBounded.exists_norm_le
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop r)] with n hn
    exact observe_mem hν hv ht ⟨a,b,fun z hz => ⟨hd hz,mem_ball_zero_iff.mpr ((hr z hz).trans_lt hn)⟩,hp⟩ hX
  exact (VonNeumannAlgebra.mem_commutant_iff.mp hm B hB).symm

/-- A uniform order estimate on bounded regions suffices for the restricted net. -/
theorem bounded_side_local {R : ℝ × ℂ → Motion H} {κ : ℝ → H →L[ℂ] H} {ι : Type*}
    (g : Germ R κ ι)
    (hg : ∀ k, ∀ L > (0:ℝ), ∃ C : ℝ, 0 ≤ C ∧ ∀ D : Set ℂ, IsOpen D → Bornology.IsBounded D →
      ((∀ y ∈ D, L ≤ y.re) ∨ (∀ y ∈ D, y.re ≤ -L) ∨ (∀ y ∈ D, L ≤ y.im) ∨ ∀ y ∈ D, y.im ≤ -L) →
      ∀ B ∈ N D, ∀ a ≥ L, ∀ c ≥ L, ∀ s ∈ Ioc (0:ℝ) L,
        ‖g.op k (a + s) s * B * κ c - κ a * B * g.op k s (s + c)‖ ≤ C * s * ‖B‖) :
    g.Local (sided N) := by
  refine local_of_side g (fun _ _ => localNet_mono hν hv ht (empty_subset _)) fun k L hL => ?_
  obtain ⟨C,hC,h⟩ := hg k L hL
  refine ⟨C*3,by positivity,fun D hD hd B hB a ha c hc s hs => ?_⟩
  have hb := (truncate_generated hν hv ht D).uniform hB
  rw [show C*3*s*‖B‖ = C*s*‖B‖*3 by ring]
  refine sandwich_uniform (mul_nonneg hC hs.1.le) hb _ _ _ _ fun n X hX =>
    h _ (hD.inter Metric.isOpen_ball) (Metric.isBounded_ball.subset inter_subset_right) ?_ X hX a ha c hc s hs
  rcases hd with hd | hd | hd | hd
  · exact Or.inl fun y hy => hd y hy.1
  · exact Or.inr (Or.inl fun y hy => hd y hy.1)
  · exact Or.inr (Or.inr (Or.inl fun y hy => hd y hy.1))
  · exact Or.inr (Or.inr (Or.inr fun y hy => hd y hy.1))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial
