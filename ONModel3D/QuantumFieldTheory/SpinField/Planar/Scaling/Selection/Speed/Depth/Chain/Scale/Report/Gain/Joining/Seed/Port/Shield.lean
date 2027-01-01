module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Port.Pins
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Port.Target
import ONModel3D.QuantumFieldTheory.SpinField.Critical.ContactShell

/-! Pay for all angular pin sets simultaneously on the true joint
law with a finite list of single-generation controls. -/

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


open UniqueCFT.Report (Law)
variable [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Fintype U] [MeasurableSpace U] [MeasurableSingletonClass U]
    {ν : ProbabilityMeasure Ω} {ρ : Tier.Route A (Word A m)}
    {J : Word A m → Law U} {b : U → A} {G : Balance.Book (Word A m) U}
    {q : Reference.Letters A} {κ δ : ℝ} {P : Sensor A 0 L}
    (hν : IsFreeBoundaryState betaChi ν) (r : Rows D A)
    (t : Balance.Track A ρ J b G) (p : Prices D A)
    (hp : Reported ν q P κ δ) (h : Extract.Plane r P v R)
    (hf : Fits (canvas L (combine R m)) D.region (translation m L v))

local notation "vol" => (r.volume t p hν)
local notation "π" => (chart (A := A) (U := U) h.room hf)
local notation "a₀" => (Extract.field hν r t p hp h)

open Stress.Fixed.Gap.Screen.Grid (mem_move_box)
variable {n t₀ : ℕ} {ε : ℝ}

set_option maxHeartbeats 800000 in
include hf in
theorem shield [MeasurableSpace.CountableOrCountablyGenerated
      (Tape A (combine R m) (canvas L (combine R m))) (Tape A (combine R m) (canvas L (combine R m)))]
    (g : (vol).Readings) (ht : 1 ≤ t₀) (hn : n+t₀ ≤ combine R m)
    (hc : ∀ i ∈ box n, Control D (vol).weight L t₀ (width m • v + i) ε) :
    Shielded P (a₀ g).joint.toMeasure t₀ n ε := by
  refine pins hν r t p hp h hf g (by omega) ?_
  intro i hi T _ _
  refine target_price h.room hf (hc i hi) ht
    (Critical.mem_box_norm.mpr ((Critical.mem_box_norm.mp hi).trans (Nat.cast_le.mpr (by omega)))) ?_
  intro j hj
  have hd := mem_move_box.mp hj
  rw [dist_eq_norm] at hd
  refine Critical.mem_box_norm.mpr ((norm_le_norm_sub_add j i).trans
    ((add_le_add hd (Critical.mem_box_norm.mp hi)).trans ?_))
  rw [add_comm,← Nat.cast_add]
  exact Nat.cast_le.mpr hn

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Port
end
