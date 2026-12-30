module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Reflect.Lift.Hole
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Reflect.Lift.Value

/-! One fine alarm and the common pair reading on the fine table. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Reflect

namespace Lift

open MeasureTheory Reference Carrier Readout
open Critical NonGaussian Stress.Fixed
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open Recovery.Layer.Band
open Recovery.Letter (Word Sensor)
open Carrier.Spin (cellValue)
open UniqueCFT.Report (Law)

local notation "Ω" => SpinConfiguration 2
local notation "moveBox" => StatisticalMechanics.move

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {f g a : (Site → A) → ℝ} {M ℓ ℓ' l r r' s s' : ℕ} {x z : Site}
    {P : Sensor A 0 ℓ} {Q : Sensor A 0 ℓ'} {ν : ProbabilityMeasure Ω}
    {p q : Letters A} {κ κ₀ δ κ' δ' H K D : ℝ} (T : Site → Word A M → Law A)

/-- One fine alarm against a coarse pair. Only the alarm is transported
through the annulus. The farther coarse endpoint pays for the residual. -/
theorem intersection (hν : IsFreeBoundaryState betaChi ν) (hc : Wall.Cuts ν H)
    (hp : Reported ν p P κ δ) (hq : Reported ν q Q κ' δ')
    (he : Q.read = (Tree.one P M T).output.read) (hw : width ℓ' = width ℓ*width M)
    (hk : 0 < κ₀) (hk' : κ₀ ≤ 1) (hT : ∀ i y b, κ₀ ≤ (T i y).mass b)
    (hf : Reads (box (4*l)) f) (hg : Reads (moveBox x (box r)) g)
    (hr : r < s) (hfg : ∀ w, f w ≤ g w)
    (hd : 4*((reach M l z:ℝ)+(width M:ℝ)*s) < dist z (width M • x))
    (ha : Reads (moveBox z (box r')) a) (hr' : r' < s') (ht : s' ≤ reach M l z)
    (hK : 0 ≤ K) (h : Wall.Split ν (width ℓ*s') (width ℓ*reach M l z) K D) :
    expect p (along T f * a) ≤
      K * expect p a * ((κ₀⁻¹)^27 * expect q f) +
      H^2 * (D * Wall.cost (width ℓ • z) (width ℓ*s') (cellValue P a) *
        Wall.cost (width ℓ' • x) (width ℓ'*s) (cellValue Q g)) := by
  let t := reach M l z
  let O := moveBox z (box t)
  obtain ⟨G,hG,hlow,hup,hfee⟩ := hole T hf hk hk' hT hg hr hfg hd
  have hsep : Disjoint (region M (box (4*l)) \ O) O :=
    Finset.disjoint_left.mpr fun _ hi ho => (Finset.mem_sdiff.mp hi).2 ho
  have ho : Wall.Outside (width ℓ • z) (width ℓ*t) (cellValue P G) :=
    outside hG hsep P (le_combine _ _)
  have hU : ∀ σ, cellValue P G σ ≤ cellValue Q g σ := by
    rw [← value T hg he]
    exact hG.value_mono (reads T hg) hup P
  have hJ := hg.localize Q (combine_le ℓ' hr)
  have hA := ha.localize P (combine_le ℓ hr')
  have hs : 0 < width ℓ'*s := Nat.mul_pos (width_pos _) (by omega)
  have hs' : 0 < width ℓ*s' := Nat.mul_pos (width_pos _) (by omega)
  have ht' := Nat.mul_le_mul_left (width ℓ) ht

  have h₀ := (h.residual hν hs' ht' hK hA).near hν hc (hs'.trans_le ht') hs
    hA.bounded (hG.value_bounded P) (fun σ => (hG.value_unit P σ).1) ho hJ
    (separated_cube hw hd) hU
  have hv : Disjoint (moveBox z (box r')) (region M (box (4*l)) \ O) :=
    hsep.symm.mono_left (Finset.map_subset_map.mpr (Cut.box_subset (hr'.le.trans ht)))
  rw [mul_comm (along T f)]
  refine (ha.pair_le (reads T hf) hG hlow hv hp).trans (h₀.trans ?_)
  rw [ha.value_mean hp,hG.value_mean hp]
  have h₁ := hfee p
  rw [expected T hf he hp hq] at h₁
  exact add_le_add (mul_le_mul_of_nonneg_left h₁ (mul_nonneg hK (ha.expect_nonneg p))) le_rfl

end Lift

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Reflect
end
