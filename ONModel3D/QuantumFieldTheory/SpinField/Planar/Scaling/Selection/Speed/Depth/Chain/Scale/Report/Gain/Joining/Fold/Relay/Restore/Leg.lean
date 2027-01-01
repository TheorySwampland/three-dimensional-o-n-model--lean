module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Restore.Reading
import Mathlib.Tactic.Positivity

/-! Replace a single lattice spin by a capped sensor value. The uniform pointwise cap is retained alongside the two first-moment error bounds. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Restore

set_option maxHeartbeats 1500000

open Critical MeasureTheory NonGaussian StatisticalMechanics
open Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Mesh.Root
open Stress.Fixed.Gap.Report (Test)
open WallGate.Door (predict)
open Reference Recovery.Letter
open Recovery.Letter.Restart (Repeated)
open Block (width width_pos center region)
open TreeJet (Kernel)
open TreeJet.Layout (Room diameter bias)
open TreeJet.Elevation (height)
open Recovery.Layer.Band.Tree (combine iterate)
open Real Finset Filter
open scoped Classical Topology

local notation "Ω" => SpinConfiguration 2
variable {ν : ProbabilityMeasure Ω} {hν : IsFreeBoundaryState betaChi ν}
    {m N j d k n₀ L r : ℕ} {p x y : Site} {a : Signal.Mark} {ρ q : Spacing}
    {C D δ η : ℝ}
local notation "z" => center 0 L (Prod.fst a)
local notation "t" => diameter ρ a
local notation "wall" => (diameter ρ a * width L)
local notation "W₀" => TreeJet.Layout.sensor m N ρ j a

open Meet.Terminal (rule)
variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {K : Channel (width m) A} {S : Finset Site} {P : Sensor A 0 L}
local notation "scale" => TreeJet.Layout.depth m (j^N) t
local notation "H" => TreeJet.Layout.reach m (j^N) t
local notation "X₀" => TreeJet.Thick.origin hν q (Prod.snd (Prod.snd a))

structure Ready (hν : IsFreeBoundaryState betaChi ν) (hc : Meet.Mixing.Interior K)
    (P : Sensor A 0 L) (N j : ℕ) (ρ : Spacing) (D η : ℝ) : Prop where
  large : 1 ≤ D
  upper : ρ.val ≤ 1
  repeated : Repeated L P.read
  uniform : TreeJet.Elevation.Uniform hν ρ D
  accurate : ∃ δ k n₀, Passive hc P j δ ∧ TreeJet.Thick.Twin ν δ k n₀ j ∧
    k ≤ N ∧ n₀ ≤ j ∧ D * exp (-((j:ℝ)^2)) ≤ η

theorem leg {hc : Meet.Mixing.Interior K}
    (b : Ready hν hc P N j ρ D η)
    (h : Layout.Placed m N j t a.1) (e : TreeJet.Entry.support K W₀ ⊆ S)
    (hy : dist z y ≤ 10*(width L:ℝ)) (hq : |q.val⁻¹ / width L - (a.2.1:ℝ)| ≤ 2) :
    let f := reading hν P e q y
    (∀ i, |f i| ≤ D) ∧
      TreeJet.Replace.Leg ν X₀ ((TreeJet.Entry.sample K _ e).shifted P y f) wall D η := by
  intro f
  obtain ⟨δ,k,n₀,hw,hv,hk,hn,he⟩ := b.accurate
  have h₀ := large h
  have h₁ := aligned (ρ := ρ) hy
  have h₂ : n₀ ≤ wall := by
    have hh := h.room.fits
    have hs := (Nat.le_mul_of_pos_left _ (width_pos m)).trans hh
    have hj : j ≤ Survey.thickness 4 (j^N) :=
      (Nat.le_self_pow (by have := h.exponent; omega : N ≠ 0) j).trans
        ((le_max_right 1 _).trans (Nat.le_self_pow (by decide : (4:ℕ) ≠ 0) _))
    exact (by omega : n₀ ≤ t).trans (Nat.le_mul_of_pos_right _ (width_pos L))
  have h₃ : height L t ≤ wall := Nat.mul_le_mul_right _ (Nat.div_le_self ..)
  have hD := zero_lt_one.trans_le b.large
  obtain ⟨hl,hu⟩ := size b.upper h₀ hq
  have ht : Test (predict (height L t) X₀) D :=
    b.uniform (q := q) (strength h₀ _) (WallGate.origin_mem _) hl hu _
  obtain ⟨hf,hv,hπ⟩ := recover h hc b.repeated hw hv hk h₂ hy hD ht e
  have hY := ((TreeJet.Entry.sample K _ e).value_test P hf).comp (continuous_shift (-y)).measurable
  have hb : IsBoundedObservable ((TreeJet.Entry.sample K _ e).shifted P y f) := ⟨hY.1,D,hY.2⟩
  have hx := TreeJet.Thick.origin_bounded hν q a.2.2
  refine ⟨hf,TreeJet.Entry.radius_pos y h.room h₁,hx,origin_local hν _ _ _,hY,
    TreeJet.Replace.housed P hc h.room h₁ e _,?_,?_,?_⟩
  · intro σ
    rw [← TreeJet.Elevation.tower hx h₃]
    exact ht.mean (updateLaw betaChi (box (wall-1)) σ).toMeasure
  · exact (equality _ _ h₃ hx hb ν).trans_le (hv.trans he)
  exact (equality _ _ h₃ hx hb (freeCube _)).trans_le (hπ.trans he)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Restore
end
