module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Mobius.Step
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Repeated elimination on magnetic tables at a conformal cluster law. Each
step gains the twentieth power of the scale in the common price of all
conformal images. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Mobius

open QFTInfra.Foundation QFTInfra.CFT Critical NonGaussian MeasureTheory Filter
open Stress (magneticExtension)
open Stress.Insertion.Radial (UnitRadius)
open Equator.Rigid (normalizedKernel Measured)
open Uniqueness.Rank.Radial.Wall.Read (space)
open Eliminate (Label realize low step rows decay kernel size invert column_bound dual_bound gram)
open ContinuousLinearMap (adjoint)
open scoped Ring InnerProductSpace Topology

namespace Table

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {F : LatticeFamily} {p : RealTest}
    {Q : FieldLaw 2} {Δ M : ℝ} {X : Table}

abbrev Inside := Label (unit/4) (unit/2)

abbrev Outside := Label (1/4) (1/2)

variable [FiniteDimensional ℝ (low Q Δ 44)] {κ : Type} [Fintype κ]
    (e : OrthonormalBasis κ ℝ (low Q Δ 44))

/-- The coefficients which are read outside. -/
def reader (c : κ → Inside →₀ ℝ) (d : κ → Outside →₀ ℝ) : space Q Δ →L[ℝ] low Q Δ 44 :=
  let g := adjoint (realize e d Q Δ)
  ((g.comp (realize e c Q Δ))⁻¹ʳ).comp g

/-- The elimination at the unit scale, followed by the return to the unit
frame. -/
def advance (c : κ → Inside →₀ ℝ) (d : κ → Outside →₀ ℝ) (B : ℕ) (X : Table) : Table :=
  stretch Δ (B:ℝ)⁻¹ (erase e c (reader e c d) X)

/-- Low energies can be removed from magnetic tables with any fixed
number of inner tables. The common price of all conformal images then
decays with the twentieth power of the scale. There is no condition on
the other physical charges. -/
theorem eliminate (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField F) (hp : p ≠ 0)
    (hw : Measured ν F p) (hQ : Q ∈ clusterLaws ν F p)
    (s : Letter.Packet.Field.Radial.System Q Δ) :
    ∃ c : κ → Inside →₀ ℝ, (low Q Δ 44).orthogonalProjectionOnto.comp (realize e c Q Δ) = 1 ∧
      ‖realize e c Q Δ‖ ≤ 2 ∧ ∀ᶠ B : ℕ in atTop, ∃ d : κ → Outside →₀ ℝ,
        let g := adjoint (realize e d Q Δ)
        ‖g‖ ≤ 2 ∧ ‖g.comp (realize e c Q Δ) - 1‖ ≤ 1/4 ∧
        IsUnit (g.comp (realize e c Q Δ)) ∧ ‖(g.comp (realize e c Q Δ))⁻¹ʳ‖ ≤ 2 ∧
        ∀ {X : Table} {M : ℝ}, X ∈ Clean (Inner 0 unit) → Moved hν F p Q Δ X 0 unit M →
          Moved hν F p Q Δ (erase e c (reader e c d) X) 0 (B*unit) (((B:ℝ)⁻¹)^20 * M) := by
  have hu := unit_pos
  have hu₁ : unit ≤ 1/1024 := le_rfl
  have hK := s.geometry.conformal
  obtain ⟨c,hc,hf⟩ := rows e (Template.dense_of_cluster hν hS hp hQ s
    (show 0 < unit/4 by positivity) (show unit/4 < unit/2 by linarith only [hu])
    (show unit/2 < 1 by linarith only [hu₁])) zero_lt_one
  have hfc := column_bound hf
  refine ⟨c,hc,hfc,?_⟩
  choose A hA using fun i => moved_exists (hν := hν) hS hp hw hQ s.geometry.pair
    (clean_mono (inner_ball 0 unit) (clean_tab (r := unit) (by linarith only [hu]) (c i)))
  have hA' (i) : 0 ≤ A i := (hA i).nonneg hu hQ
  obtain ⟨C₁,hC₁,h₁⟩ := sphere_bound hν
  let A₀ := 1 + 4*C₁ * ∑ i, A i + 9*C₁
  have hsum : 0 ≤ ∑ i, A i := Finset.sum_nonneg fun i _ => hA' i
  have hA₀ : 0 ≤ A₀ := by unfold A₀; positivity
  filter_upwards [contraction hν hS hp hQ s hA₀,eventually_ge_atTop 2] with B hB hB₂
  have hB' : (2:ℝ) ≤ B := by exact_mod_cast hB₂
  have hBpos : (0:ℝ) < B := by linarith only [hB']
  let δ := ((B:ℝ)^44)⁻¹
  have hδ : 0 < δ := by unfold δ; positivity
  have hδ' : δ ≤ 1/8 := by
    rw [show (1/8:ℝ) = 8⁻¹ by norm_num]
    refine inv_anti₀ (by norm_num) ((show (8:ℝ) ≤ 2^44 by norm_num).trans ?_)
    exact pow_le_pow_left₀ (by norm_num) hB' 44
  obtain ⟨d,_,hd⟩ := rows e (Template.dense_of_cluster hν hS hp hQ s
    (show (0:ℝ) < 1/4 by norm_num) (show (1:ℝ)/4 < 1/2 by norm_num) (by norm_num)) hδ
  obtain ⟨he,hg⟩ := dual_bound hd (hδ'.trans (by norm_num))
  have hm := gram hc hfc (he.trans hδ')
  obtain ⟨hunit,hi⟩ := invert (hm.trans (by norm_num : (1:ℝ)/4 ≤ 1/2))
  refine ⟨d,hg,hm,hunit,hi,?_⟩
  intro X M hX hM
  have hM₀ := hM.nonneg hu hQ
  have hX₁ : X ∈ Clean (Inner 0 1) := clean_mono (inner_mono (by linarith only [hu₁])) hX
  have hstate : ‖state (normalizedKernel Q) Δ X‖ ≤ C₁*M := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [← real_inner_self_eq_norm_sq,inner_state hK hX₁ hX₁,mul_comm]
    exact h₁ hS hp hQ hK hu (by linarith only [hu₁]) one_pos hX hM
  have hG : ‖reader e c d‖ ≤ 4 := by
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    exact (mul_le_mul hi hg (norm_nonneg (adjoint (realize e d Q Δ))) (by norm_num)).trans
      (by norm_num)
  have hstep := hM.erase e hA hu hQ hG hstate
  have hclean := clean_erase (r := unit) e (by linarith only [hu]) c (reader e c d) hX
  refine hB hM₀ hδ.le (le_of_eq (mul_inv_cancel₀ (by positivity))) hclean (hstep.mono ?_) ?_
  · have h₂ : 0 ≤ C₁*M := by positivity
    have h₃ : M + 4*(C₁*M) * ∑ i, A i = (1 + 4*C₁ * ∑ i, A i) * M := by ring
    rw [h₃]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) hM₀
  · intro t ht
    have hst := state_erase hK (by linarith only [hu₁] : unit/2 ≤ 1) c
      (adjoint (realize e d Q Δ)) ((adjoint (realize e d Q Δ)).comp (realize e c Q Δ))⁻¹ʳ X (e := e)
    change state _ Δ (erase e c (reader e c d) X) = _ at hst
    rw [hst]
    have h₂ := decay s (by norm_num : (0:ℝ) ≤ 44) ht he
      (kernel hunit (state (normalizedKernel Q) Δ X))
    rw [Real.rpow_ofNat] at h₂
    refine h₂.trans (mul_le_mul_of_nonneg_left ?_ (by have := ht.1; positivity))
    refine ((Renew.remainder _ _ _).le_of_opNorm_le (size hfc hg hi) _).trans ?_
    refine (mul_le_mul_of_nonneg_left hstate (by norm_num)).trans ?_
    have h₃ : 9*(C₁*M) = (9*C₁)*M := by ring
    rw [h₃]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) hM₀

/-- Any number of steps. The scale, the inner and the outer tables do not
depend on the input or on the number of steps. -/
theorem chain (hν : IsFreeBoundaryState betaChi ν) {c : κ → Inside →₀ ℝ}
    {d : κ → Outside →₀ ℝ} {B : ℕ} (hB : 1 ≤ B)
    (h : ∀ {X : Table} {M : ℝ}, X ∈ Clean (Inner 0 unit) → Moved hν F p Q Δ X 0 unit M →
      Moved hν F p Q Δ (erase e c (reader e c d) X) 0 (B*unit) (((B:ℝ)⁻¹)^20 * M))
    (hX : X ∈ Clean (Inner 0 unit)) (hM : Moved hν F p Q Δ X 0 unit M) (n : ℕ) :
    (advance e c d B)^[n] X ∈ Clean (Inner 0 unit) ∧
      Moved hν F p Q Δ ((advance e c d B)^[n] X) 0 unit ((((B:ℝ)⁻¹)^20)^n * M) := by
  have hu := unit_pos
  have hB' : (1:ℝ) ≤ B := by exact_mod_cast hB
  have hBpos : (0:ℝ) < B := by linarith only [hB']
  induction n with
  | zero =>
    rw [Function.iterate_zero,id,pow_zero,one_mul]
    exact ⟨hX,hM⟩
  | succ n ih =>
    obtain ⟨h₁,h₂⟩ := ih
    rw [Function.iterate_succ_apply']
    have h₃ := clean_erase (r := unit) e (by linarith only [hu]) c (reader e c d) h₁
    have ht : 0 < (B:ℝ)⁻¹ := inv_pos.mpr hBpos
    constructor
    · refine clean_mono ?_ (clean_push _ (smul_right_injective _ ht.ne').injOn h₃)
      rintro _ ⟨x,hx,rfl⟩
      refine ⟨smul_ne_zero ht.ne' hx.1,?_⟩
      have h := hx.2
      rw [sub_zero] at h
      change radius ((B:ℝ)⁻¹ • x - 0) < unit
      rw [sub_zero,Stress.Geometry.radius_smul ht.le]
      exact (mul_le_of_le_one_left (radius_nonneg _) (inv_le_one_of_one_le₀ hB')).trans_lt h
    · have h₄ := (h h₁ h₂).zoom (v := 0) ht (clean_mono (show Inner 0 unit ⊆ Ball 0 (B*unit) from
        fun x hx => hx.2.trans_le (le_mul_of_one_le_left hu.le hB')) h₃)
      rw [zoom_zero,smul_zero,add_zero,inv_mul_cancel_left₀ hBpos.ne'] at h₄
      rw [pow_succ,mul_comm (_^n) (_^20),mul_assoc]
      exact h₄

end Table

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Mobius
end
