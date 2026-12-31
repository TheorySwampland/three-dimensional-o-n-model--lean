module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Bright.Span
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Bright.Total
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Duality.Density
import UniqueCFT.Entropy.Kosaki.Kaplansky.Density
import UniqueCFT.Entropy.Planar.Net
import Mathlib.Tactic.Positivity

/-! The cone-preserving unit ball spans a bounded strong-star
approximation of each local operator. The same net controls the
operator and its adjoint on every finite collection of vectors. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Bright

open UniqueCFT.Entropy.PulseWord.Algebra (Conjugation)
open Filter Set
open scoped Pointwise Topology

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {N : Set ℂ → VonNeumannAlgebra H} {M D : VonNeumannAlgebra H} {P : Set H}
    {C : Conjugation H} {T m A : H →L[ℂ] H} {K ε : ℝ}

def contractions (M : VonNeumannAlgebra H) (P : Set H) : Set (H →L[ℂ] H) :=
  {B | B ∈ M ∧ ‖B‖ ≤ 1 ∧ ∀ x ∈ P, B x ∈ P}

theorem span_mem (ha : A ∈ Submodule.span ℂ (contractions M P)) : A ∈ M :=
  (show Submodule.span ℂ (contractions M P) ≤ M.toStarSubalgebra.toSubalgebra.toSubmodule
    from Submodule.span_le.mpr fun _ h => h.1) ha

private theorem positives_span (h : Heated N D P C T m) :
    Submodule.span ℂ (positiveMaps M P : Set (H →L[ℂ] H)) ≤
      Submodule.span ℂ (contractions M P) := by
  refine Submodule.span_le.mpr fun B hb => ?_
  let c := (‖B‖ + 1)⁻¹
  have hc : 0 < c := inv_pos.mpr (add_pos_of_nonneg_of_pos (norm_nonneg _) one_pos)
  have hn : ‖(c:ℂ) • B‖ ≤ 1 := by
    rw [norm_smul,Complex.norm_real,Real.norm_of_nonneg hc.le]
    exact inv_mul_le_one_of_le₀ (le_add_of_nonneg_right zero_le_one) (add_nonneg (norm_nonneg _) zero_le_one)
  have hp : (c:ℂ) • B ∈ contractions M P :=
    ⟨M.toStarSubalgebra.smul_mem hb.1 _,hn,fun x hx => h.cone_scale hc.le (hb.2 x hx)⟩
  have hm := (Submodule.span ℂ (contractions M P)).smul_mem (c:ℂ)⁻¹ (Submodule.subset_span hp)
  rwa [inv_smul_smul₀ (Complex.ofReal_ne_zero.mpr hc.ne')] at hm

open UniqueCFT.Entropy.Planar (dual mem_dual)

private theorem bicommutant (hg : Generates M P) (ha : A ∈ M) :
    A ∈ (StarAlgebra.adjoin ℂ (positiveMaps M P : Set (H →L[ℂ] H)) :
      Set (H →L[ℂ] H)).centralizer.centralizer := by
  let S := StarAlgebra.adjoin ℂ (positiveMaps M P : Set (H →L[ℂ] H))
  have hm := hg (dual (S : Set _)).commutant (fun B hb hp =>
    VonNeumannAlgebra.mem_commutant_iff.mpr fun _ hy =>
      (mem_dual.mp hy B (.inl (StarAlgebra.subset_adjoin ℂ
        (positiveMaps M P : Set (H →L[ℂ] H)) (show B ∈ positiveMaps M P from ⟨hb,hp⟩)))).symm)
  intro B hB
  have ht : B ∈ dual (S : Set _) := by
    refine mem_dual.mpr fun Z hz => hB Z ?_
    rcases hz with hz|hz
    · exact hz
    have hz' : star Z ∈ S := hz
    change Z ∈ S
    simpa only [star_star] using star_mem hz'
  exact VonNeumannAlgebra.mem_commutant_iff.mp (hm ha) B ht

section Real

open Equator.Loop.Time.Lower.Duality (toReal_centralizer restrict_star)

local instance : InnerProductSpace ℝ H := InnerProductSpace.rclikeToReal ℂ _
local instance : IsScalarTower ℝ ℂ H := IsScalarTower.restrictScalars ℝ ℂ H

private theorem finite (h : Heated N D P C T m) (hg : Generates M P)
    (ha : A ∈ M) (hK : ‖A‖ < K) (w : Finset H) (he : 0 < ε) :
    ∃ B ∈ Submodule.span ℂ (contractions M P), ‖B‖ < K ∧
      ∀ v ∈ w, dist (A v) (B v) < ε ∧ dist (star A v) (star B v) < ε := by
  have hr : ‖A.restrictScalars ℝ‖ < K := by rwa [ContinuousLinearMap.norm_restrictScalars]
  obtain ⟨_,⟨B,hB,rfl⟩,hb,hx⟩ := UniqueCFT.Entropy.Kosaki.Kaplansky.exists_bounded
    (toReal_centralizer _ _ (bicommutant hg ha)) hr w he
  rw [ContinuousLinearMap.norm_restrictScalars] at hb
  refine ⟨B,positives_span h ?_,hb,fun v hv => ?_⟩
  · obtain ⟨_,_,⟨board⟩⟩ := h.board
    change B ∈ (StarAlgebra.adjoin ℂ (positiveMaps M P : Set (H →L[ℂ] H))).toSubalgebra.toSubmodule at hB
    rwa [StarAlgebra.adjoin_eq_span,Set.union_eq_left.mpr (maps_closed board),
      (positiveMaps M P).closure_eq] at hB
  obtain ⟨hl,hr⟩ := hx v hv
  rw [← restrict_star,← restrict_star] at hr
  exact ⟨hl,hr⟩

end Real

theorem Generates.bounded (h : Heated N D P C T m) (hg : Generates M P)
    (ha : A ∈ M) (hK : ‖A‖ < K) :
    ∃ B : Finset H × ℕ → H →L[ℂ] H,
      (∀ i, B i ∈ Submodule.span ℂ (contractions M P) ∧ ‖B i‖ < K) ∧
      ∀ x, Tendsto (fun i => B i x) atTop (𝓝 (A x)) ∧
        Tendsto (fun i => star (B i) x) atTop (𝓝 (star A x)) := by
  classical
  let e (n : ℕ) := 1/((n:ℝ)+1)
  choose B hB hn ht using fun i : Finset H × ℕ =>
    finite h hg ha hK i.1 (show 0 < e i.2 by unfold e; positivity)
  refine ⟨B,fun i => ⟨hB i,hn i⟩,fun x => ?_⟩
  have hd : Tendsto e atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hc : Tendsto (fun i => (B i x,star (B i) x)) atTop (𝓝 (A x,star A x)) := by
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    obtain ⟨n,hn⟩ := eventually_atTop.mp (hd.eventually_lt_const hε)
    refine eventually_atTop.mpr ⟨({x},n),fun i hi => ?_⟩
    obtain ⟨hl,hr⟩ := ht i x (hi.1 (Finset.mem_singleton_self _))
    rw [dist_comm,Prod.dist_eq]
    exact (max_lt hl hr).trans (hn _ hi.2)
  exact ⟨hc.fst_nhds,hc.snd_nhds⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Bright
end
