module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Mobius.Chain
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Mobius.Limit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The elimination written with correlations only. In this form a field may
sit at the center. Such a table is a limit of tables which avoid the
center. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Mobius

open QFTInfra.Foundation QFTInfra.CFT Filter
open Critical.Interaction (Kernel)
open Stress (magneticExtension)
open Equator.Rigid (normalizedKernel)
open Uniqueness.Rank.Radial.Wall.Read (space)
open Eliminate (Label pointVector realize realize_apply low)
open ContinuousLinearMap (adjoint)
open scoped Ring InnerProductSpace Topology

namespace Table

variable {K : Kernel 2} {Δ : ℝ} {κ : Type} [Fintype κ] {X : Table} {Q : FieldLaw 2}

/-- The coefficient of one inner table. It is a finite combination of
correlations with the outer tables. -/
def coef (K : Kernel 2) (Δ : ℝ) (N : κ → κ → ℝ) (g : κ → Table) (i : κ) (X : Table) : ℝ :=
  ∑ j, N i j * value K (act Δ (sphere 0 1 one_pos) (g j) * X)

/-- The elimination at the unit scale, written with correlations only. -/
def cut (K : Kernel 2) (Δ : ℝ) (N : κ → κ → ℝ) (f g : κ → Table) (X : Table) : Table :=
  X - ∑ i, coef K Δ N g i X • f i

variable [FiniteDimensional ℝ (low Q Δ 44)] (e : OrthonormalBasis κ ℝ (low Q Δ 44))

/-- The inverse matrix of the finite channel. -/
def gate (c : κ → Inside →₀ ℝ) (d : κ → Outside →₀ ℝ) (i j : κ) : ℝ :=
  ⟪e i,((adjoint (realize e d Q Δ)).comp (realize e c Q Δ))⁻¹ʳ (e j)⟫_ℝ

theorem coef_reader (hK : (magneticExtension (normalizedKernel Q)).IsConformal fun _ => Δ)
    (c : κ → Inside →₀ ℝ) (d : κ → Outside →₀ ℝ) (hX : X ∈ Clean (Inner 0 1)) (i : κ) :
    coef (normalizedKernel Q) Δ (gate e c d) (fun j => tab (d j)) i X =
      ⟪e i,reader e c d (state (normalizedKernel Q) Δ X)⟫_ℝ := by
  classical
  let x := state (normalizedKernel Q) Δ X
  let g := adjoint (realize e d Q Δ)
  let D := (g.comp (realize e c Q Δ))⁻¹ʳ
  have hg (j : κ) : ⟪e j,g x⟫_ℝ = value (normalizedKernel Q)
      (act Δ (sphere 0 1 one_pos) (tab (d j)) * X) := by
    have h₁ : ⟪e j,g x⟫_ℝ = ⟪realize e d Q Δ (e j),x⟫_ℝ :=
      ContinuousLinearMap.adjoint_inner_right _ _ _
    have h₂ : realize e d Q Δ (e j) = state (normalizedKernel Q) Δ (tab (d j)) := by
      rw [realize_apply,state_tab hK (by norm_num)]
      simp only [orthonormal_iff_ite.mp e.orthonormal,ite_smul,one_smul,zero_smul,
        Finset.sum_ite_eq',Finset.mem_univ,ite_true]
    rw [h₁,h₂,inner_state hK (clean_tab (by norm_num) (d j)) hX]
  have hx : D (g x) = ∑ j, ⟪e j,g x⟫_ℝ • D (e j) := by
    conv_lhs => rw [← e.sum_repr' (g x)]
    simp only [map_sum,map_smul]
  change _ = ⟪e i,D (g x)⟫_ℝ
  rw [hx,inner_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  refine Eq.trans ?_ (real_inner_smul_right (e i) (D (e j)) _).symm
  rw [hg,mul_comm]
  rfl

/-- Away from the center both forms of the elimination agree. -/
theorem cut_erase (hK : (magneticExtension (normalizedKernel Q)).IsConformal fun _ => Δ)
    (c : κ → Inside →₀ ℝ) (d : κ → Outside →₀ ℝ) (hX : X ∈ Clean (Inner 0 1)) :
    cut (normalizedKernel Q) Δ (gate e c d) (fun i => tab (c i)) (fun j => tab (d j)) X =
      erase e c (reader e c d) X := by
  rw [cut,erase]
  exact congrArg (X - ·) (Finset.sum_congr rfl fun i _ => by rw [coef_reader e hK c d hX i])

/-- Move a point at the origin slightly upwards. -/
def nudge (a : ℕ) (x : Point 2) : Point 2 :=
  if x = 0 then (unit/2/((a:ℝ)+1)) • up else x

theorem radius_nudge (a : ℕ) : radius ((unit/2/((a:ℝ)+1)) • up) = unit/2/((a:ℝ)+1) := by
  have := unit_pos
  rw [Stress.Geometry.radius_smul (by positivity),radius_up,mul_one]

theorem radius_zero : radius (0 : Point 2) = 0 := by simp [radius]

/-- Every table near the origin is a limit of tables which avoid it. -/
theorem nudge_limit (hX : X ∈ Clean (Ball 0 unit)) :
    Converges atTop (fun a => push (nudge a) (fun _ => 1) X) X (Ball 0 unit) ∧
      ∀ᶠ a in atTop, push (nudge a) (fun _ => 1) X ∈ Clean (Inner 0 unit) := by
  classical
  obtain ⟨V,hV,hX'⟩ := clean_finite hX
  have hu := unit_pos
  have hsmall : Tendsto (fun a : ℕ => unit/2/((a:ℝ)+1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  constructor
  · have h := (Converges.const (l := atTop (α := ℕ)) hX').push (f := nudge) (f₀ := id)
      (u := fun _ _ => 1) (u₀ := fun _ => 1) (fun x₀ _ x hx => ⟨?_,tendsto_const_nhds⟩)
      Function.injective_id.injOn
    · rw [push_id hX' (fun _ _ => rfl) fun _ _ => rfl,Set.image_id] at h
      exact h.mono hV
    refine hx.congr_dist ?_
    refine squeeze_zero (fun _ => dist_nonneg) (fun a => ?_) hsmall
    unfold nudge
    split
    · rename_i h
      rw [h,dist_comm,dist_zero_right]
      exact (Current.Multiple.norm_le_radius _).trans_eq (radius_nudge a)
    · rw [dist_self]
      positivity
  · have hpos (x : Point 2) (hx : x ≠ 0) : ∀ᶠ a : ℕ in atTop, unit/2/((a:ℝ)+1) < radius x :=
      hsmall.eventually_lt_const (Stress.Geometry.radius_pos hx)
    have hall : ∀ᶠ a : ℕ in atTop, ∀ x ∈ V, x ≠ 0 → unit/2/((a:ℝ)+1) < radius x :=
      (Finset.eventually_all V).mpr fun x _ => by
        by_cases hx : x = 0
        · exact .of_forall fun _ h => (h hx).elim
        · exact (hpos x hx).mono fun _ h _ => h
    filter_upwards [hall] with a ha
    refine clean_mono ?_ (clean_push _ (f := nudge a) (fun x hx y hy h => ?_) hX')
    · rintro _ ⟨x,hx,rfl⟩
      unfold nudge
      split
      · refine ⟨fun h => ?_,?_⟩
        · have := radius_nudge a
          rw [h,radius_zero] at this
          have h' : 0 < unit/2/((a:ℝ)+1) := by positivity
          exact h'.ne this
        · rw [sub_zero,radius_nudge]
          refine (div_le_self (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) a])).trans_lt ?_
          linarith only [hu]
      · rename_i h
        exact ⟨h,hV hx⟩
    · unfold nudge at h
      by_cases hx₀ : x = 0 <;> by_cases hy₀ : y = 0
      · rw [hx₀,hy₀]
      · rw [ite_eq_left hx₀,ite_eq_right hy₀] at h
        have := ha y hy hy₀
        rw [← h,radius_nudge] at this
        exact this.false.elim
      · rw [ite_eq_right hx₀,ite_eq_left hy₀] at h
        have := ha x hx hx₀
        rw [h,radius_nudge] at this
        exact this.false.elim
      · rwa [ite_eq_right hx₀,ite_eq_right hy₀] at h

end Table

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Mobius
end
