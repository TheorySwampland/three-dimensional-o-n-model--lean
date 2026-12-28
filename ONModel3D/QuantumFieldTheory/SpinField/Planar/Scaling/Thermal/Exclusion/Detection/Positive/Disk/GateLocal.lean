module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk.GateMap

/-! The angular gate belongs to the full magnetic square
algebra, hence commutes with every exterior preparation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk

open Filter MeasureTheory StatisticalMechanics PhaseDiagram Function
open scoped Classical InnerProductSpace Topology
open Wall (Observable vacuum)
open Transfer (plane)
open Rank (Patch element coord bottom)
open FixedCenter.Large.Projection (lift inner_lift)

variable {h : ℕ}

namespace Gibbs.Bin

open Split (Mask Core Rim Base Outer rim separate trial readings radial density)
open Cross.Plane (State value agrees)

variable {S : Mask h} {J : Type} (b : Bin S J) (j : J)

variable (hh : 1 ≤ h)

include hh in
theorem gate_attach {f : ℕ → Test (Patch h)}
    (hb : ∀ n, ‖(reading (f n)).val‖ ≤ 1)
    (ht : ∀ᵐ σ ∂vacuum, Tendsto (fun n => f n (coord h σ))
      atTop (𝓝 (b.mark j (coord h σ))))
    (U : Exterior h) (p : Test (Patch h)) :
    Tendsto (fun n => attach U (lift (f n * p))) atTop
      (𝓝 (b.operator j (attach U (lift p)))) := by
  rw [operator_apply,attach_lift hh,← Split.trial_product]
  refine (b.gate_limit j (product U p) hb ht).congr fun n => ?_
  rw [attach_lift hh,← Split.trial_product]
  refine congrArg (trial h) (ContinuousMap.ext fun σ => ?_)
  exact mul_left_comm _ _ _

theorem gate_local : (extension hh).Local (b.operator j) := by
  rw [(extension hh).local_iff_dense (intertwines hh) (total hh) (attach_inner hh) dense]
  obtain ⟨f,hb,ht,_⟩ := b.bridge j
  intro U V p q
  have ha (x : Square.Space h) : (extension hh).base x = attach (anchor h) x :=
    congrArg (fun T : Square.Space h →L[ℝ] State => T x) (extension_base hh)
  rw [ha,ha]
  have he (W Z : Exterior h) := (b.gate_attach j hh hb ht W p).inner
    (𝕜 := ℝ) (tendsto_const_nhds (x := attach Z (lift q)))
  refine tendsto_nhds_unique (he U V)
    (((he (anchor h) (anchor h)).mul_const (coupling U V)).congr fun n => ?_)
  rw [attach_inner hh,attach_inner hh,anchor_norm,mul_one]

end Gibbs.Bin

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk
end
