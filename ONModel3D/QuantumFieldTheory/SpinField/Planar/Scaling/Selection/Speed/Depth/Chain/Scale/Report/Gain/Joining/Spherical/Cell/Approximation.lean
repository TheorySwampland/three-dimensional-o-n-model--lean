module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Cell.Across
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Testing

/-! Pass from finite signed readers to the actual local reader. Extract one coefficient for both components before testing any displacement. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining

namespace Spherical

open Critical MeasureTheory QFTInfra.Foundation Stress
open Critical.Interaction (Kernel)
open Stress.Shear.Net
open Stress.Shear.Positive (vacuum)
open scoped RealInnerProductSpace

variable {Q : FieldLaw 2} {K : Kernel 2} {Δ : ℝ}

namespace Cell

open Filter
open Planar.Recovery.Layer.Match
open Planar.Recovery.Layer.Match.Sphere.Row (pair)
open Stress.Shear.Net.Window (Atom radial)
open Stress.Multiple.Expansion.Window (Block)
open scoped Topology
open Reference StatisticalMechanics
open Planar.Recovery.Letter
open Planar.Recovery.Letter.Restart.Symmetry (Group3 bits)
open Letter.Packet.Field (Inside Near FiniteReadout)
open Letter.Packet.Sensor (Approaches)
open Meet.Restart (shift preserving)
open UniqueCFT.Report (Law)

variable {G : Reference.Source} {X Y : Sphere.Row}
    {A : Type} [Fintype A] {W U : Reader (A × Tag.Bits)} {ψ : RealTest}
    {p r c C a b : ℝ} {j : Fin 2} {ρ : Group3 →* Equiv.Perm A}

theorem residue (h : ∀ j, MemLp (spin ψ j) 2 Q.toMeasure) (hc : 0 < c)
    (ha : ∀ j, Across Q p (error ψ W c j)) : Residue Q ψ W p := by
  let b (j) := (16:ℝ)^(2*p) * ∫ ω, error ψ W c j ω * error ψ W c j ω ∂Q.toMeasure
  have hb (j) : 0 ≤ b j := mul_nonneg (by positivity) (integral_nonneg fun _ =>
    mul_self_nonneg _)
  refine ⟨c,hc,∑ j, b j,Finset.sum_nonneg (fun j _ => hb j),fun j =>
    ⟨error_measurable ..,error_mem (h j) _ _,fun i => ?_⟩⟩
  refine (ha j i).trans (div_le_div_of_nonneg_right ?_ (by positivity))
  exact Finset.single_le_sum (f := b) (fun j _ => hb j) (Finset.mem_univ j)

theorem approximate (hc : ConformalLaw Q Δ) (ho : Interaction.OrthogonalLaw Q)
    (hr : r < 1/2) (hw : Inside W r)
    (he : Letter.Packet.Field.Symmetry.Almost (bits ρ) Q W)
    (hn : Near Q U a W) (hm : ∀ j, MemLp (spin ψ j) 2 Q.toMeasure)
    (hl : 0 < c)
    (h : ∀ V, FiniteReadout (bits ρ) V → Near Q U a V →
      ∃ x ∈ Set.Icc c b, ∀ j, Across Q p (error ψ V x j)) :
    Residue Q ψ W p := by
  obtain ⟨Y,hY,hy⟩ := Letter.Packet.Field.approximates hc ho hr (bits ρ)
    W hw (Letter.Packet.Field.at_origin he)
  obtain ⟨N,hN⟩ := eventually_atTop.1 (hn.eventually hy)
  choose x hx hpair using fun n : ℕ => h (Y (n+N)) (hY _) (hN _ (Nat.le_add_left _ _))
  obtain ⟨z,hz,φ,hφ,ht⟩ := isCompact_Icc.tendsto_subseq hx
  let V := fun n => Y (φ n + N)
  have hv : Approaches Q V W := by
    filter_upwards [hy] with ω hω
    exact fun a => (hω a).comp ((tendsto_add_atTop_nat N).comp hφ.tendsto_atTop)
  refine residue hm (hl.trans_le hz.1) fun j => Across.limit hc (hm j) hv ht
    (b := b) ?_ (fun n => hpair (φ n) j)
  intro n
  rw [Function.comp_apply,abs_of_pos (hl.trans_le (hx _).1)]
  exact (hx _).2

end Cell

end Spherical

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining
end
