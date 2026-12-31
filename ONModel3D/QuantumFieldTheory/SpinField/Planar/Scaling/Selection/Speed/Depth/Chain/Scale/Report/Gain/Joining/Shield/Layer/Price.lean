module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Layer.Joint
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Physical.Rim
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Grade.Result
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Tier.Near

/-! Pay simultaneously for the local mark and the smaller-rim
prediction. The physical observation may have extra sites outside
the comparison box. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Layer

open Finset MeasureTheory ProbabilityTheory StatisticalMechanics
open UniqueCFT.Report (Law)
open Recovery.Letter (Word)
open Carrier.Tier (coarse mix)
open Raw (Draw Evidence Weight Probe)
open Stress.Fixed.Construction.Mesh.Root.Block (index tile)
open LayerBridge.Exterior (read)
open Joining.Seed
open scoped Classical ENNReal ProbabilityTheory

namespace Lottery

variable {F C E W : Type} [Fintype F] [Fintype C] [Fintype E]
    [Nonempty F] [Nonempty C] [MeasurableSpace F] [MeasurableSingletonClass F]
    [MeasurableSpace C] [MeasurableSingletonClass C]
    [MeasurableSpace E] [MeasurableSingletonClass E]
    {ℓ N t : ℕ} {S : Set Site} {i : ↥(box N)} {Λ T : Finset Site}
    {P : Recovery.Letter.Sensor F 0 ℓ} {K : F → Law C} {J : C → Law E}
    [Fintype W] [MeasurableSpace W] [MeasurableSingletonClass W]
    {w : Weight Λ W} {u : Probe Λ W} {D : Evidence W}
local notation "Ω" => SpinConfiguration 2
open Carrier.Balance (Image)
open Frontier (Bounded)
variable {ν : ProbabilityMeasure Ω} {π : W → Word (F × C × E) N}

open Carrier (words)
open Stress.Fixed.Gap.Report (Test)
variable {p : Reference.Letters (F × C)}

namespace Table

variable (a : Table w ν π P K J) (h : Factors π u D ℓ S T i t)

open Frontier.Letter.Physical (rimCost)
open Carrier.Tier (Masks records_draw)
open Recovery.Layer.Band (domain)

variable {δ δ₀ A c θ : ℝ}

theorem move_domain (ht : 16 ≤ t) (hR : StatisticalMechanics.move i.val (box t) ⊆ box N) :
    4 ≤ N ∧ StatisticalMechanics.move i.val (domain t) ⊆ domain N := by
  have ends (d : ℤ) (hd : |d| ≤ (t:ℤ)) (j : Fin 3) :
      -(N:ℤ) ≤ i.val j + d ∧ i.val j + d ≤ (N:ℤ) := by
    have hx : (fun a => i.val a+d) ∈ StatisticalMechanics.move i.val (box t) :=
      Reflect.Trial.in_window.mpr fun a => by simpa using hd
    exact (StatisticalMechanics.PhaseDiagram.Pressure.box_mem_iff _ _).mp (hR hx) j
  have hp (j) := ends t (by simp) j
  have hn (j) := ends (-(t:ℤ)) (by simp) j
  refine ⟨by have := hp 0; have := hn 0; omega,?_⟩
  intro v hv
  change v ∈ box (N-4)
  refine (StatisticalMechanics.PhaseDiagram.Pressure.box_mem_iff _ _).mpr fun j => ?_
  have := hp j
  have := hn j
  have hh := abs_le.mp ((Reflect.Trial.in_window (t := t-4)).mp hv j)
  omega

local instance tapeDiscrete : DiscreteMeasurableSpace (Word (C × E) N) :=
  ⟨fun s => s.to_countable.measurableSet⟩

variable [Nonempty E] [IsProbabilityMeasure w.law]
    [MeasurableSpace.CountableOrCountablyGenerated (Draw Λ W) (Draw Λ W)]

include a in
theorem price (he : Factors π u u.wall ℓ S T i t)
    (hc : Grade.Price ν δ₀ A c) (hr : u.ref = w)
    (hv : Masks P (Carrier.Tier.coarse P K) δ) (hd : δ ≤ δ₀)
    (ht : 16 ≤ t) (hT : StatisticalMechanics.move i.val (box t) ⊆ T)
    (hN : T ⊆ box N) (hθ : 0 < θ) :
    (∫ y, rimCost u y ∂w.law) ≤ 2*(A*(1+(t:ℝ))^2*Real.exp (-(c*t))) ∧
    (∫ y, u.hit θ y ∂w.law) ≤ 8/θ*(A*(1+(t:ℝ))^2*Real.exp (-(c*t))) := by
  have hP := records_draw (mix P (Carrier.Tier.coarse P K) S) ν N
  have g := a.visit he hP
  obtain ⟨hn,hb⟩ := move_domain ht (hT.trans hN)
  have hs : (mix P (Carrier.Tier.coarse P K) S).Small N
      (StatisticalMechanics.move i.val (domain t)) δ₀ :=
    fun z hz => (hv S N hn z (hb hz)).trans hd
  refine ⟨?_,hc.hit g hr hP hs ht hT hN hθ⟩
  unfold rimCost
  rw [hr]
  exact hc g he.adds hP hs ht hT hN

end Table

end Lottery

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Layer
end
