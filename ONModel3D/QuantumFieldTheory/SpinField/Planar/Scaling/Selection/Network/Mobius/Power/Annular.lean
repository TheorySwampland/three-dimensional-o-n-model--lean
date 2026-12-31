module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Mobius.Weight
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! Read the complementary tables at an arbitrary spectral height,
independent of the band retained for the later radial query. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Mobius.Table.Power.Annular

open QFTInfra.Foundation Critical Filter
open Stress (magneticExtension)
open Equator.Rigid (normalizedKernel)
open Uniqueness.Rank.Radial.Wall.Read (space)
open Eliminate (Label realize realize_apply low)
open ContinuousLinearMap (adjoint)
open scoped Ring InnerProductSpace Topology

variable {Q : FieldLaw 2} {Δ a b P : ℝ} {X : Table} {κ : Type} [Fintype κ]
    [FiniteDimensional ℝ (low Q Δ P)] (e : OrthonormalBasis κ ℝ (low Q Δ P))
    (c : κ → Label a b →₀ ℝ) (d : κ → Outside →₀ ℝ)

/-- Solve the finite pairing equation on radial states. -/
def reader : space Q Δ →L[ℝ] low Q Δ P :=
  let g := adjoint (realize e d Q Δ)
  (g.comp (realize e c Q Δ))⁻¹ʳ.comp g

/-- The inverse pairing entries. -/
def gate (i j : κ) : ℝ :=
  ⟪e i,((adjoint (realize e d Q Δ)).comp (realize e c Q Δ))⁻¹ʳ (e j)⟫_ℝ

/-- The kit associated with this pair of annuli. -/
def kit : Kit κ := ⟨gate e c d,fun i => tab (c i),fun j => tab (d j)⟩

theorem coef_reader (hK : (magneticExtension (normalizedKernel Q)).IsConformal fun _ => Δ)
    (hX : X ∈ Clean (Inner 0 1)) (i : κ) :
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

theorem cut_erase (hK : (magneticExtension (normalizedKernel Q)).IsConformal fun _ => Δ)
    (hX : X ∈ Clean (Inner 0 1)) :
    cut (normalizedKernel Q) Δ (gate e c d) (fun i => tab (c i)) (fun j => tab (d j)) X =
      erase e c (reader e c d) X := by
  rw [cut,erase]
  exact congrArg (X - ·) (Finset.sum_congr rfl fun i _ => by rw [coef_reader e c d hK hX i])

theorem coef_limit (sys : Letter.Packet.Field.Radial.System Q Δ)
    (hX : X ∈ Clean (Ball 0 unit)) (i : κ) :
    Tendsto (fun a => coef (normalizedKernel Q) Δ (gate e c d) (fun j => tab (d j)) i
      (push (nudge a) (fun _ => 1) X)) atTop
        (𝓝 (coef (normalizedKernel Q) Δ (gate e c d) (fun j => tab (d j)) i X)) := by
  have hs := symmetric sys.geometry.conformal
  refine tendsto_finsetSum _ fun j _ => Tendsto.const_mul _ ?_
  have hg : act Δ (sphere 0 1 one_pos) (tab (d j)) ∈ Clean (Outer 0 1) := by
    refine clean_mono ?_ (clean_act _ (clean_tab (r := 1) (by norm_num) (d j)) fun h => h.1 rfl)
    rintro _ ⟨x,hx,rfl⟩
    exact sphere_inner one_pos hx
  have hd : Disjoint (Outer 0 1) (Ball 0 unit) := by
    refine Set.disjoint_left.mpr fun x hx hy => ?_
    have h₁ : 1 < radius (x - 0) := hx
    have h₂ : radius (x - 0) < unit := hy
    have h₃ : unit ≤ 1/1024 := le_rfl
    linarith only [h₁,h₂,h₃]
  refine (((Converges.const (l := atTop) hg).mul (nudge_limit hX).1 hd).value
    (K := fun _ => normalizedKernel Q) ?_ (fun _ => hs) hs)
  exact fun n i x x₀ hx ht => (sys.geometry.continuous n i x₀ hx).tendsto.comp ht

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Mobius.Table.Power.Annular
end
