module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Perturb.Smooth
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Duality.Density
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Orbit
import UniqueCFT.Analysis.Modular.Smooth
import UniqueCFT.Analysis.Modular.Generation.Test
import UniqueCFT.Entropy.Kosaki.Kaplansky.Density
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Module

/-! Entire modular orbits approximate each self-adjoint element strongly
with its exact norm bound. The real smooth core identifies the bicommutant,
so Kaplansky density applies to the algebra of initial values. Only the
vacuum vector has to be approximated before using cyclicity. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Perturb

open Filter Set
open UniqueCFT.Modular
open Loop.Time.Lower.Duality (toReal_centralizer restrict_star)
open scoped Topology ComplexConjugate

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : VonNeumannAlgebra H} {Ω : H} (h : Cyclic M Ω) (h' : Cyclic M.commutant Ω)
    {Y : H →L[ℂ] H}

private def orbitAlgebra : StarSubalgebra ℂ (H →L[ℂ] H) where
  carrier := {A | ∃ V, Orbit h h' V ∧ V 0 = A}
  add_mem' := by
    rintro _ _ ⟨V,hV,rfl⟩ ⟨W,hW,rfl⟩
    exact ⟨_,hV.add hW,rfl⟩
  mul_mem' := by
    rintro _ _ ⟨V,hV,rfl⟩ ⟨W,hW,rfl⟩
    exact ⟨_,hV.mul hW,rfl⟩
  algebraMap_mem' r := ⟨_,Orbit.const r,(Algebra.algebraMap_eq_smul_one r).symm⟩
  star_mem' := by
    rintro _ ⟨V,hV,rfl⟩
    exact ⟨_,hV.adjoint,by rw [map_zero]⟩

private theorem in_bicommutant (hY : Y ∈ M) :
    Y ∈ (orbitAlgebra h h' : Set (H →L[ℂ] H)).centralizer.centralizer := by
  apply Set.mem_centralizer_iff.mpr
  intro B hB
  have hb : B ∈ M.commutant := by
    apply (smoothCore h h').commutant
    intro V hV
    have hv : V 0 ∈ orbitAlgebra h h' := ⟨_,orbit_of_smooth hV,by simp⟩
    exact DFunLike.congr_fun (Set.mem_centralizer_iff.mp hB _ hv).symm Ω
  exact (VonNeumannAlgebra.mem_commutant_iff.mp hb _ hY).symm

section Real

local instance : InnerProductSpace ℝ H := InnerProductSpace.rclikeToReal ℂ _
local instance : IsScalarTower ℝ ℂ H := IsScalarTower.restrictScalars ℝ ℂ H

private theorem two_sided (hY : Y ∈ M) (hs : IsSelfAdjoint Y)
    {K ε : ℝ} (hK : ‖Y‖ < K) (hε : 0 < ε) :
    ∃ B ∈ orbitAlgebra h h', ‖B‖ < K ∧ ‖B Ω - Y Ω‖ < ε ∧ ‖star B Ω - Y Ω‖ < ε := by
  have hR : ‖Y.restrictScalars ℝ‖ < K := by rwa [ContinuousLinearMap.norm_restrictScalars]
  obtain ⟨_,⟨B,hB,rfl⟩,hb,he⟩ := UniqueCFT.Entropy.Kosaki.Kaplansky.exists_bounded
    (toReal_centralizer _ _ (in_bicommutant h h' hY)) hR {Ω} hε
  rw [ContinuousLinearMap.norm_restrictScalars] at hb
  obtain ⟨hl,hr⟩ := he Ω (Finset.mem_singleton_self _)
  rw [← restrict_star,← restrict_star,hs.star_eq] at hr
  rw [dist_comm,dist_eq_norm] at hl hr
  exact ⟨B,hB,hb,hl,hr⟩

end Real

private theorem self_approx (hY : Y ∈ M) (hs : IsSelfAdjoint Y)
    {K ε : ℝ} (hK : ‖Y‖ < K) (hε : 0 < ε) :
    ∃ V, Orbit h h' V ∧ ‖V 0‖ ≤ K ∧ IsSelfAdjoint (V 0) ∧ ‖V 0 Ω - Y Ω‖ ≤ ε := by
  obtain ⟨B,hB,hb,h₁,h₂⟩ := two_sided h h' hY hs hK hε
  let A := (1/2:ℂ) • (B + star B)
  have ha : A ∈ orbitAlgebra h h' := (orbitAlgebra h h').smul_mem
    (add_mem hB (star_mem hB)) _
  obtain ⟨V,hV,he⟩ := ha
  refine ⟨V,hV,?_,?_,?_⟩
  · rw [he,norm_smul]
    have hn : ‖(1/2:ℂ)‖ = 1/2 := by norm_num
    rw [hn]
    have h := norm_add_le B (star B)
    rw [norm_star] at h
    linarith only [hb,h]
  · rw [he,IsSelfAdjoint]
    simp only [A,star_smul,star_add,star_star,star_div₀,star_one,star_ofNat,add_comm]
  · have ha : A Ω - Y Ω = (1/2:ℂ) • ((B Ω - Y Ω) + (star B Ω - Y Ω)) := by
      simp only [A,smul_apply,add_apply]
      module
    rw [he,ha,norm_smul,show ‖(1/2:ℂ)‖ = 1/2 by norm_num]
    linarith only [h₁,h₂,norm_add_le (B Ω - Y Ω) (star B Ω - Y Ω)]

/-- Entire approximants with the original bound, independent of separability. -/
theorem orbit_approx (hY : Y ∈ M) (hs : IsSelfAdjoint Y) :
    ∃ V : ℕ → ℂ → H →L[ℂ] H, (∀ n, Orbit h h' (V n) ∧ ‖V n 0‖ ≤ ‖Y‖ ∧ IsSelfAdjoint (V n 0)) ∧
      ∀ x, Tendsto (fun n => V n 0 x) atTop (𝓝 (Y x)) := by
  by_cases hz : Y = 0
  · subst Y
    refine ⟨fun _ _ => (0:ℂ) • 1,fun _ => ⟨Orbit.const 0,by simp,by simp⟩,fun x => ?_⟩
    simp
  have hy := norm_pos_iff.mpr hz
  let e (n : ℕ) := 1 / ((n:ℝ) + 1)
  let A (n : ℕ) := ((1-e n : ℝ) : ℂ) • Y
  have hm (n) : A n ∈ M := M.toStarSubalgebra.smul_mem hY _
  have ha (n) : IsSelfAdjoint (A n) := by
    dsimp only [A]
    rw [IsSelfAdjoint,star_smul,hs.star_eq]
    simp
  have he (n) : 0 < e n := by unfold e; positivity
  have hb (n) : ‖A n‖ < ‖Y‖ := by
    have hc : e n ≤ 1 := (div_le_one (by positivity : 0 < (n:ℝ)+1)).mpr
      (le_add_of_nonneg_left (Nat.cast_nonneg n))
    dsimp only [A]
    rw [norm_smul,Complex.norm_real,Real.norm_of_nonneg (sub_nonneg.mpr hc)]
    exact mul_lt_of_lt_one_left hy (sub_lt_self _ (he n))
  choose V hV hc hd ht using fun n => self_approx h h' (hm n) (ha n) (hb n) (he n)
  refine ⟨V,fun n => ⟨hV n,hc n,hd n⟩,?_⟩
  have h₀ : Tendsto (fun n => V n 0 Ω) atTop (𝓝 (Y Ω)) := by
    have hl : Tendsto e atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    have h₁ : Tendsto (fun n => V n 0 Ω - A n Ω) atTop (𝓝 0) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      simp only [sub_zero]
      exact squeeze_zero (fun _ => norm_nonneg _) ht hl
    have h₂ : Tendsto (fun n => A n Ω) atTop (𝓝 (Y Ω)) := by
      have hh := ((Complex.continuous_ofReal.tendsto _).comp (hl.const_sub 1)).smul
        (tendsto_const_nhds (x := Y Ω))
      simpa only [A,smul_apply,Function.comp_def,sub_zero,Complex.ofReal_one,one_smul] using hh
    simpa only [sub_add_cancel,zero_add] using h₁.add h₂
  exact Recovery.Plane.Arm.Orbit.tendsto_strong h' (by rwa [VonNeumannAlgebra.commutant_commutant])
    (.of_forall fun n => by rw [VonNeumannAlgebra.commutant_commutant]; exact (hV n).mem 0)
    (.of_forall hc) h₀

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Perturb
