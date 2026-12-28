module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Charge
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Slope

/-! A single ordinary record slope suffices to produce all the
critical estimates used by the contact argument. The annulus and
the flat sequence are chosen after the comparison constants. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture

open NonGaussian
open Scaling.Thermal.Length.Newton.Contact (Roots)
open IntegerCharge.Growth.History (State)
open Scaling.Record.Axis (volumeWeight)
open Scaling.Record.Contact (Annulus Bounds TimeBound Concentrated Flat Late Saving)

variable {l : ℕ}

/-- Late returns and reverse cost on the same flat contact sequence. -/
@[expose] def MarkedTests (ν : State) : Prop :=
  (∃ L D, 4 ≤ L ∧ 0 ≤ D ∧ Roots 0 D L) →
  ∀ p A K M : ℝ, 3/2 < p → 0 < A → (∀ R, Charge.Regular (boxSum ν) p A R) →
    0 < K → TimeBound ν 11 K → 0 < M →
    (∀ i j : ℕ, i ≤ j → volumeWeight ν i ≤ M * volumeWeight ν j) →
    ∀ V : Annulus, 20 ≤ V.a * 2^V.L →
      ∀ u H, 0 < H → Flat ν u H → Concentrated ν u → Late ν V u ∧ Saving ν V u

/-- Choose the slope before the free state or any charge test.
The ordinary growth and the one-sided comparison do not require
either of the two marked estimates. -/
theorem prepare (hl : 4 ≤ l) :
    ∃ α : ℝ, 0 < α ∧ α < 1/12 ∧ (Region.Suffix.Bound l α →
      ∀ ν : State, IsFreeBoundaryState betaChi ν → SingleRoot ν ∧
        ∃ p A D K M : ℝ, 3/2 < p ∧ 0 < A ∧ (∀ R, Charge.Regular (boxSum ν) p A R) ∧
          0 < D ∧ Roots 0 D l ∧
          0 < K ∧ TimeBound ν 11 K ∧ 0 < M ∧
          ∀ i j : ℕ, i ≤ j → volumeWeight ν i ≤ M * volumeWeight ν j) := by
  obtain ⟨α,θ,C,hα,hα',hθ,_,hs⟩ := Completion.step hl
  refine ⟨α,hα,hα',fun hb ν hν => ?_⟩
  obtain ⟨P,η,A,hP,hη,hA,hg⟩ := hs.slope hl hα hα' hθ hb
  have hp : 3/2 < 3/2+η := lt_add_of_pos_right _ hη
  have ha := zero_lt_one.trans_le hA
  have hg' : ∀ R, Charge.Regular (boxSum ν) (3/2+η) A R := by
    rw [StatisticalMechanics.free_unique hν Threshold.free_at_chi]
    exact hg
  obtain ⟨D,K,M,hD,hr,hK,hh,hM,hw⟩ := weights_of_price hν hl hP hp ha hg'
  exact ⟨Region.Suffix.of_price hν hl hP,3/2+η,A,D,K,M,hp,ha,hg',hD,hr,hK,hh,hM,hw⟩

/-- The actual charge mass has a relative positive power at all
integer radii, together with the ordinary powers and deficit bound
in the contact criterion. -/
theorem bounds (hl : 4 ≤ l) :
    ∃ α : ℝ, 0 < α ∧ α < 1/12 ∧ (Region.Suffix.Bound l α →
      ∀ ν : State, IsFreeBoundaryState betaChi ν → MarkedTests ν → SingleRoot ν ∧ Bounds ν) := by
  obtain ⟨α,hα,hα',hs⟩ := prepare hl
  refine ⟨α,hα,hα',fun hb ν hν ht => ?_⟩
  obtain ⟨hr,p,A,D,K,M,hp,hA,hg,hD,hd,hK,hh,hM,hw⟩ := hs hb ν hν
  exact ⟨hr,bounds_of_weights hν hp hA hg (by decide : 10 ≤ 11) hK hh hM hw
    (ht ⟨l,D,hl,hD.le,hd⟩ p A K M hp hA hg hK hh hM hw)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture
