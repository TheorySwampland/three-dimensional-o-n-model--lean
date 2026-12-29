module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Amount.Info.Display
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Report.Update
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Posterior.Gibbs.Erase
import ONModel3D.StatisticalMechanics.FixedCenter.Large.Response.Chart
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold.State
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A pair of fixed Gaussian observations at each deleted bond
implements the hole weight. These auxiliary observations are used
only to describe the posterior update, and are never reported. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Match

open Filter MeasureTheory NonGaussian StatisticalMechanics PhaseDiagram
open QFTInfra.Foundation
open Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Mesh
open scoped Topology InnerProductSpace

open Root
open Stress.Fixed.Gap.Report (holeWeight holeWeight_pos holeWeight_support)
open Posterior
open StatisticalMechanics.FixedCenter.Large.Response (abs_inner_spin_le)

local notation "Config" => SpinConfiguration 2

variable {I : Type} {L : ℕ}

def bondSignal (e : Site × Fin 3) : Observable :=
  fun σ => Real.sqrt (betaChi * (1 + ⟪(σ e.1).val,(σ (target e)).val⟫_ℝ))

theorem bond_local (e : Site × Fin 3) : Block.Local L (bondSignal e) := by
  refine ⟨{e.1,target e},?_,?_⟩
  · intro σ τ h
    rw [bondSignal,bondSignal,h e.1 (by simp),h (target e) (by simp)]
  · have ht : ‖target e - e.1‖ ≤ (Block.width L : ℝ) := by
      refine le_trans ?_ (show (1:ℝ) ≤ (Block.width L : ℝ) by exact_mod_cast Block.width_pos L)
      simp [target,Pi.norm_single]
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff]
    rintro x (rfl|rfl) y (rfl|rfl)
    · simp
    · exact (norm_sub_rev ..).trans_le ht
    · exact ht
    · simp

variable (H : Finset Site) (S : I × Fin 2 → Observable) (y : I × Fin 2 → ℝ)

def extended : (I ⊕ ↥(incidentBonds H)) × Fin 2 → Observable
  | (.inl i,j) => S (i,j)
  | (.inr e,_) => bondSignal e.val

def fixed : (I ⊕ ↥(incidentBonds H)) × Fin 2 → ℝ
  | (.inl i,j) => y (i,j)
  | (.inr _,_) => 0

theorem extended_local (hl : ∀ u, Block.Local L (S u)) :
    ∀ u, Block.Local L (extended H S u)
  | (.inl i,j) => hl (i,j)
  | (.inr e,_) => bond_local e.val

theorem extended_measurable (hm : ∀ u, Measurable (S u)) :
    ∀ u, Measurable (extended H S u)
  | (.inl i,j) => hm (i,j)
  | (.inr e,_) => by
      change Measurable (bondSignal e.val)
      exact (show Continuous (bondSignal e.val) by unfold bondSignal; fun_prop).measurable

def charge (H : Finset Site) : ℝ := Real.exp (-(betaChi * (incidentBonds H).card))

theorem charge_pos (H : Finset Site) : 0 < charge H := Real.exp_pos _

variable [Fintype I]

theorem extended_likelihood (σ : Config) :
    likelihood (extended H S) (fixed H y) σ =
      charge H * holeWeight H σ * likelihood S y σ := by
  let b (e : Site × Fin 3) := ⟪(σ e.1).val,(σ (target e)).val⟫_ℝ
  have hp (e : Site × Fin 3) : 0 ≤ 1 + b e := by
    exact neg_le_iff_add_nonneg'.mp (abs_le.mp (abs_inner_spin_le (σ e.1) (σ (target e)))).1
  have hs (e : Site × Fin 3) : (bondSignal e σ)^2 = betaChi * (1 + b e) :=
    Real.sq_sqrt (mul_nonneg Threshold.betaChi_pos.le (hp e))
  have he : (∑ e : ↥(incidentBonds H), ∑ _ : Fin 2, (bondSignal e.val σ)^2) =
      2 * (betaChi * ((incidentBonds H).card + ∑ e ∈ incidentBonds H, b e)) := by
    simp only [hs,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
      ← Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_coe_sort]
    simp
  unfold likelihood charge holeWeight
  rw [← Real.exp_add,← Real.exp_add]
  apply congrArg Real.exp
  simp only [Fintype.sum_prod_type,Fintype.sum_sum_type,extended,fixed,zero_sub,neg_sq,he,b]
  ring

theorem extended_same (hS : ∀ u, Measurable (S u))
    {c v : Site} (hd : Disjoint (Block.ball c L v 3) (neighborhood H)) :
    Block.Same c L (extended H S) (extended_measurable H S hS) (fixed H y) v S hS y := by
  intro J _
  funext σ
  apply conditioned_eq_of_likelihood _ _ _ _ _ _ _ _ (mul_pos (charge_pos H) (holeWeight_pos H σ))
  intro η
  rw [extended_likelihood]
  have h : holeWeight H (fillRegion (Block.ball c L v 3 \ Block.region c L J) σ η) =
      holeWeight H σ := by
    refine holeWeight_support H fun x hx => dite_eq_right ?_
    exact fun he => Finset.disjoint_left.mp hd (Finset.mem_sdiff.mp he).1 hx
  rw [h]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Match
end
