module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Decay
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Expansion.Basis
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Radial.Eigen
import Mathlib.Tactic.Linarith

/-! The magnetic energies are discrete. A cutoff slightly above a given
energy therefore selects the same band as this energy itself. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Height

open Critical Filter Stress Stress.Insertion.Radial Stress.Multiple
open Equator.Rigid (normalizedKernel)
open Eliminate (low)
open scoped Topology InnerProductSpace

variable {Q : FieldLaw 2} {Δ d : ℝ}

private theorem distinct (s : Letter.Packet.Field.Radial.System Q Δ) {e f : ℝ} (h : e ≠ f)
    {x y : Space (magneticExtension (normalizedKernel Q)) Δ}
    (hx : Expansion.Mode (magneticExtension (normalizedKernel Q)) Δ e x)
    (hy : Expansion.Mode (magneticExtension (normalizedKernel Q)) Δ f y) : ⟪x,y⟫_ℝ = 0 := by
  have hu := Expansion.time_radius zero_le_one
  have hi := flow_symm s.geometry.conformal s.geometry.bounded hu x y
  rw [hx _ hu,hy _ hu,real_inner_smul_left,real_inner_smul_right] at hi
  have h₁ : Real.exp (-1) < 1 := (Real.exp_lt_exp.mpr (by norm_num)).trans_eq Real.exp_zero
  have hn : Real.exp (-1) ^ e ≠ Real.exp (-1) ^ f := fun he => h
    ((Real.rpow_right_inj (Real.exp_pos _) h₁.ne).mp he)
  exact (mul_eq_zero.mp (sub_eq_zero.mpr hi ▸ sub_mul _ _ _)).resolve_left (sub_ne_zero.mpr hn)

/-- No further energy enters for a sufficiently small margin. -/
theorem band_eq (s : Letter.Packet.Field.Radial.System Q Δ) (d : ℝ) :
    ∃ δ > (0 : ℝ), ∀ e, d ≤ e → e ≤ d + δ → low Q Δ e = low Q Δ d := by
  have hc := s.geometry.conformal
  have hb := s.geometry.bounded
  let m := Expansion.modes hc hb (s.finite (d+1))
  have hδ : ∃ δ > (0 : ℝ), δ ≤ 1 ∧ ∀ i, d < m.degree i → d + δ < m.degree i := by
    have h : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ i, d < m.degree i → d + δ < m.degree i := by
      refine eventually_all.mpr fun i => ?_
      by_cases hi : d < m.degree i
      · filter_upwards [(eventually_lt_nhds (sub_pos.mpr hi)).filter_mono nhdsWithin_le_nhds]
          with δ hδ _
        linarith only [hδ]
      · exact .of_forall fun _ h => (hi h).elim
    have h₀ : ∀ᶠ δ in 𝓝[>] (0 : ℝ), 0 < δ := self_mem_nhdsWithin
    obtain ⟨δ,h₁,h₂,h₃⟩ := (h.and (h₀.and
      ((eventually_le_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds))).exists
    exact ⟨δ,h₂,h₃,h₁⟩
  obtain ⟨δ,hδ,hδ',hm⟩ := hδ
  refine ⟨δ,hδ,fun e he he' => le_antisymm ?_ (band_mono he)⟩
  let n := Expansion.modes hc hb (s.finite e)
  have hn (i) : n.degree i ≤ d := by
    by_contra! hi
    have hz : (n.basis i).val = 0 := by
      have hx : (n.basis i).val ∈ low Q Δ (d+1) :=
        band_mono (he'.trans (add_le_add_right hδ' d)) (n.basis i).property
      have ho : (⟨_,hx⟩ : low Q Δ (d+1)) = 0 := by
        rw [← m.basis.sum_repr' ⟨_,hx⟩]
        refine Finset.sum_eq_zero fun j _ => ?_
        have hz : ⟪m.basis j,(⟨_,hx⟩ : low Q Δ (d+1))⟫_ℝ = 0 := by
          refine distinct s (fun h => ?_) (m.law j) (n.law i)
          have h₁ := hm j (h ▸ hi)
          exact (((n.range i).2.trans he').trans_lt h₁).ne h.symm
        rw [hz,zero_smul]
      exact congrArg Subtype.val ho
    have hu := n.basis.orthonormal.1 i
    rw [show n.basis i = 0 from Subtype.ext hz,norm_zero] at hu
    exact zero_ne_one hu
  intro v hv
  have hs := congrArg Subtype.val (n.basis.sum_repr ⟨v,hv⟩)
  change _ = v at hs
  rw [← hs,Submodule.coe_sum]
  refine Submodule.sum_mem _ fun i _ => ?_
  rw [Submodule.coe_smul]
  exact Submodule.smul_mem _ _ (band_mono (hn i) (Eigen.band (n.law i)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Height
end
