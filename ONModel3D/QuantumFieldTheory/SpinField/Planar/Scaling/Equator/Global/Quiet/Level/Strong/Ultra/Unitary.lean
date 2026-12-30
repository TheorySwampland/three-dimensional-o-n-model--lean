module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Strong.Ultra.Local
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Unit representatives and an internal unitary realizing the action
of a physical local unitary at one vector. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Strong

open Filter Equator.Loop.Time.Light Ultra
open scoped Topology

variable {ι : Type*} {E : ι → Type*} [∀ i, NormedAddCommGroup (E i)]
    [∀ i, InnerProductSpace ℂ (E i)] [∀ i, CompleteSpace (E i)] {U : Ultrafilter ι}
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {J : H →ₗᵢ[ℂ] Ultra.Space U E} {A : VonNeumannAlgebra H}
    {D : ∀ i, VonNeumannAlgebra (E i)}

variable {n : ι → ℕ} (hn : Tendsto n U atTop)

omit [∀ i, CompleteSpace (E i)] in
include hn in
theorem unit_section {x : Ultra.Space U E} (hx : ‖x‖ = 1) :
    ∃ X : Ultra.sections E, Ultra.vector U X = x ∧ ∀ᶠ i in U, ‖X.val i‖ = 1 := by
  obtain ⟨Y,rfl⟩ := vector_surjective U hn x
  let Z (i : ι) := ((‖Y.val i‖⁻¹ : ℝ) : ℂ) • Y.val i
  have hz (i) (hi : 0 < ‖Y.val i‖) : ‖Z i‖ = 1 := by
    unfold Z
    rw [norm_smul,Complex.norm_real,Real.norm_of_nonneg (inv_pos.mpr hi).le,
      inv_mul_cancel₀ hi.ne']
  have hb (i) : ‖Z i‖ ≤ 1 := by
    rcases (norm_nonneg (Y.val i)).eq_or_lt with he|he
    · simp [Z,norm_eq_zero.mp he.symm]
    exact (hz i he).le
  let X : Ultra.sections E := ⟨Z,1,hb⟩
  have ht := norm_vector U Y
  rw [hx] at ht
  have hp := ht.eventually_const_lt zero_lt_one
  refine ⟨X,?_,hp.mono fun i hi => hz i hi⟩
  apply sub_eq_zero.mp
  rw [← map_sub,← norm_eq_zero]
  refine tendsto_nhds_unique (norm_vector U (X-Y)) ?_
  have hh := ((tendsto_const_nhds (x := (1:ℝ))).sub ht).abs
  rw [sub_self,abs_zero] at hh
  refine hh.congr' ?_
  filter_upwards [hp] with i hi
  change |1-‖Y.val i‖| = ‖((‖Y.val i‖⁻¹ : ℝ) : ℂ) • Y.val i - Y.val i‖
  have he : ((‖Y.val i‖⁻¹ : ℝ) : ℂ) • Y.val i - Y.val i =
      ((‖Y.val i‖⁻¹ - 1 : ℝ) : ℂ) • Y.val i := by
    rw [Complex.ofReal_sub,Complex.ofReal_one,sub_smul,one_smul]
  rw [he,norm_smul,Complex.norm_real,Real.norm_eq_abs]
  exact (show |1-‖Y.val i‖| = |(‖Y.val i‖⁻¹ - 1) * ‖Y.val i‖| by
    rw [sub_mul,inv_mul_cancel₀ hi.ne',one_mul]).trans (by rw [abs_mul,abs_of_pos hi])

private theorem near_unitary (M : VonNeumannAlgebra H) (x y : H) {δ : ℝ} (hδ : 0 < δ) :
    ∃ u : unitary (H →L[ℂ] H), u.val ∈ M ∧
      ∀ v : unitary (H →L[ℂ] H), v.val ∈ M → ‖y-u.val x‖^2 ≤ ‖y-v.val x‖^2 + δ := by
  let S := {r : ℝ | ∃ v : unitary (H →L[ℂ] H), v.val ∈ M ∧ r = ‖y-v.val x‖^2}
  have hs : S.Nonempty := ⟨_,1,one_mem _,rfl⟩
  have hb : BddBelow S := by
    refine ⟨0,?_⟩
    rintro _ ⟨v,_,rfl⟩
    exact sq_nonneg _
  obtain ⟨r,⟨u,hu,rfl⟩,hr⟩ := exists_lt_of_csInf_lt hs (lt_add_of_pos_right (sInf S) hδ)
  exact ⟨u,hu,fun v hv => hr.le.trans
    (add_le_add (csInf_le hb (show ‖y-v.val x‖^2 ∈ S from ⟨v,hv,rfl⟩)) le_rfl)⟩

def unitaryFamily (u : ∀ i, unitary (E i →L[ℂ] E i)) : Ultra.operators E :=
  ⟨fun i => (u i).val,1,fun i => (u i).val.opNorm_le_bound zero_le_one fun x =>
    (Unitary.norm_map (u i) x).trans_le (one_mul _).ge⟩

include hn

theorem Local.unitary_at (h : Local J A D) {u : unitary (H →L[ℂ] H)}
    (hu : u.val ∈ A) {x : H} (hx : ‖x‖ = 1) :
    ∃ v : ∀ i, unitary (E i →L[ℂ] E i), (∀ i, (v i).val ∈ D i) ∧
      operator U (unitaryFamily v) (J x) = J (u.val x) := by
  obtain ⟨X,hX,h₁⟩ := unit_section hn (show ‖J x‖ = 1 by rw [J.norm_map,hx])
  obtain ⟨Y,hY,h₂⟩ := unit_section hn (show ‖J (u.val x)‖ = 1 by
    rw [J.norm_map,Unitary.norm_map,hx])
  let δ (i : ι) := 1/((n i : ℝ)+1)
  have hd : Tendsto δ U (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat.comp hn
  choose v hv he using fun i => near_unitary (D i) (X.val i) (Y.val i)
    (show 0 < δ i by unfold δ; positivity)
  refine ⟨v,hv,?_⟩
  rw [← hX,← hY,operator_vector,eq_comm,← sub_eq_zero,← map_sub,← norm_eq_zero,
    ← sq_eq_zero_iff]
  refine tendsto_nhds_unique ((norm_vector U _).pow 2) ?_
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [h₁,h₂,hd.eventually_lt_const (half_pos hε),
    h.close hu hX hY (show 0 < ε/16 by positivity)] with i h₁' h₂' hδ hc
  obtain ⟨v',hv',he'⟩ := Read.exists_unitary h₂' h₁' (show 0 < ε/16 by positivity) hc
  rw [VonNeumannAlgebra.commutant_commutant] at hv'
  change dist (‖Y.val i - (v i).val (X.val i)‖^2) 0 < ε
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (sq_nonneg _)]
  exact (he i v' hv').trans_lt (by linarith only [he',hδ])

theorem Local.unitary_action (h : Local J A D) {u : unitary (H →L[ℂ] H)}
    (hu : u.val ∈ A) (x : H) :
    ∃ v : ∀ i, unitary (E i →L[ℂ] E i), (∀ i, (v i).val ∈ D i) ∧
      operator U (unitaryFamily v) (J x) = J (u.val x) := by
  by_cases hx : x = 0
  · exact ⟨fun _ => 1,fun _ => one_mem _,by simp [hx]⟩
  let c : ℂ := (‖x‖⁻¹ : ℝ)
  have hp := norm_pos_iff.mpr hx
  have hc : c ≠ 0 := Complex.ofReal_ne_zero.mpr (inv_pos.mpr hp).ne'
  have he : ‖c • x‖ = 1 := by
    rw [norm_smul,show ‖c‖ = ‖x‖⁻¹ from Complex.norm_of_nonneg (inv_pos.mpr hp).le,inv_mul_cancel₀ hp.ne']
  obtain ⟨v,hv,hh⟩ := h.unitary_at hn hu he
  rw [map_smul,map_smul,map_smul,map_smul] at hh
  exact ⟨v,hv,smul_right_injective _ hc hh⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Strong
end
