module

public import UniqueCFT.Analysis.Rigidity.Ward.Dilation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Radial.Chart
import Mathlib.Analysis.Calculus.Deriv.AffineMap
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic.NormNum

/-! A finite collection of poles does not separate the set of translations in dimension three. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Axis.Mixed.Moving

open UniqueCFT.Rigidity.Ward
open UniqueCFT.Rigidity.Profile (place separation Config)
open QFTInfra.Foundation (Point radius)
open QFTInfra.CFT (inversion)
open Stress.Geometry (radius_sq radius_pos)
open Stress.Insertion.Radial (inv_twice inv_injective inv_radius)
open Filter Finset
open scoped Topology

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem constant {S : Set (Point 2)} (hs : S.Finite) (f : Point 2 → V)
    (h : ∀ (z : ℝ → Point 2) (b : Point 2) (t : ℝ),
      HasDerivAt z b t → z t ∉ S → HasDerivAt (f ∘ z) 0 t)
    {u v : Point 2} (hu : u ∉ S) (hv : v ∉ S) : f u = f v := by
  have hr : 1 < Module.rank ℝ (Point 2) := by
    change 1 < Module.rank ℝ (Fin 3 → ℝ)
    rw [rank_fun,Fintype.card_fin,Module.rank_self,mul_one]
    exact_mod_cast (show (1:ℕ) < 3 from by decide)
  have hp := (hs.countable.isPathConnected_compl_of_one_lt_rank hr).isConnected.isPreconnected
  let _ : PreconnectedSpace ↥(Sᶜ) := isPreconnected_iff_preconnectedSpace.mp hp
  have he : IsLocallyConstant (fun x : ↥(Sᶜ) => f x.val) := by
    apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro x
    obtain ⟨r,hr,hx⟩ := Metric.isOpen_iff.mp hs.isClosed.isOpen_compl _ x.property
    filter_upwards [continuous_subtypeVal.continuousAt.preimage_mem_nhds
      (Metric.ball_mem_nhds x.val hr)] with y hy
    let z := AffineMap.lineMap (k := ℝ) x.val y.val
    let D := z ⁻¹' Metric.ball x.val r
    have hD : IsOpen D := Metric.isOpen_ball.preimage AffineMap.lineMap_continuous
    have hc : Convex ℝ D := (convex_ball x.val r).affine_preimage z
    have hd (t : ℝ) (ht : t ∈ D) : HasDerivAt (f ∘ z) 0 t :=
      h z _ t (AffineMap.hasDerivAt_lineMap ..) (hx ht)
    have h₀ : 0 ∈ D := by
      change z 0 ∈ Metric.ball x.val r
      rw [show z 0 = x.val from AffineMap.lineMap_apply_zero ..]
      exact Metric.mem_ball_self hr
    have h₁ : 1 ∈ D := by
      change z 1 ∈ Metric.ball x.val r
      rw [show z 1 = y.val from AffineMap.lineMap_apply_one ..]
      exact hy
    simpa only [Function.comp_apply,z,AffineMap.lineMap_apply_zero,AffineMap.lineMap_apply_one]
      using hD.is_const_of_deriv_eq_zero hc.isPreconnected
        (fun t ht => (hd t ht).differentiableAt.differentiableWithinAt)
        (fun t ht => (hd t ht).deriv) h₁ h₀
  exact he.apply_eq_of_preconnectedSpace ⟨u,hu⟩ ⟨v,hv⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Axis.Mixed.Moving
end
