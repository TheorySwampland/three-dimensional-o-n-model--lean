module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Port.Visible
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Port.Control
import Mathlib.Tactic.Linarith

/-! The projected angular endpoint only examines one tile inside
the inner half of a single-generation observation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Port

open Finset MeasureTheory ProbabilityTheory StatisticalMechanics
open Shield.Raw (Weight Evidence Draw)
open Posterior
open Recovery.Letter (Sensor Word)
open Shield.Frontier (Reads Compare)
local notation "Ω" => SpinConfiguration 2
open scoped Classical ProbabilityTheory

open NonGaussian Carrier
open Joining.Experiment (Layout Rows Prices)
open Recovery.Layer.Band.Tree (combine group)
open Stress.Fixed.Construction.Mesh.Root.Block (width center region tile)

variable {A U : Type} [Nonempty A] [Nonempty U] {m R L : ℕ} {v : Site}
    {Γ : Finset Site} {D : Layout m}


open Stress.Fixed.Construction.Mesh.Root
variable {n t : ℕ} {i : Site} {T : Finset Site}

open Shield.Layer (Pixel)
open Shield.Lattice
open Stress.Fixed.Gap.Screen.Grid (mem_move_box)
variable {r w : ℕ} {p : Pixel D} {x y : Site} {σ : Shield.Layer.Sensor D}

variable [Fintype A] [Fintype U] [MeasurableSpace A] [MeasurableSpace U]
    [MeasurableSingletonClass A] [MeasurableSingletonClass U]
    {μ : Weight D.region (D.State A U)} {ε : ℝ}

set_option maxHeartbeats 600000 in
theorem target_price (h : ∀ a ∈ box R, v+a ∈ D.leaf)
    (hf : Fits (canvas L (combine R m)) D.region (translation m L v))
    (hp : Control D μ L t (width m • v + i) ε)
    (ht : 1 ≤ t) (hi : i ∈ box (combine R m))
    (hw : Trace.window t i ⊆ box (combine R m)) :
    Posterior.Priced μ (broad D v R L T) (brief D v R L t i (T ∩ Trace.window t i))
      (Posterior.target L i ∘ (chart h hf).view) ε := by
  obtain ⟨s,σ,g,hg⟩ := hp
  refine hg _ _ (visible g le_rfl hw) _ ?_
  intro a b _ hab
  funext z
  let u : ↥(canvas L (combine R m)) := ⟨z.val,includes hi z.property⟩
  have hd := center_near (m := m) (N := 0) (ℓ := L) (a := 0)
    (move_tile.mpr z.property : translation m L v + z.val ∈ tile 0 L (width m • v + i))
  rw [centerAt,size_self,dist_comm] at hd
  have ht' : (1:ℝ) ≤ t := by exact_mod_cast ht
  have hr (x : Draw D.region (D.State A U)) :
      (Posterior.target L i ∘ (chart h hf).view) x z = x.1 (hf.embed u) :=
    congrFun (congrArg Prod.fst (record_setup ((chart (A := A) (U := U) h hf).view x))) u
  rw [hr,hr]
  exact hab (hf.embed u) (hd.le.trans (by linarith only [ht']))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Port
end
