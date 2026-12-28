module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Substitute.Channel

/-! For each realized history, apply the good-input prior comparison
to the two actual wall posteriors. The overhead is charged separately. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Substitute

open MeasureTheory StatisticalMechanics Finset
open NonGaussian (betaChi)
open Critical
open Stress.Fixed.Construction.Displacement.Report
open Magnetic (Sample Tag On fill)
open LayerBridge.Exterior (read)
open scoped ENNReal

variable {ν : Channel.State} {J W P Z U L : Finset Site} {D : Finset White.Tag}
    {A : Finset Tag} {X : ℝ}

open Magnetic (Entry Inside old labels nextDensity prediction)
open UniqueCFT.Entropy
open scoped Real

variable {Q : Finset Site} {j : Tag} {E : Set Sample} {a C : ℝ}

/-- The prior comparison on the selected inputs uses the actual
posterior channels for this history, including all Gaussian reports. -/
def Compares (ν : Channel.State) (X : ℝ) (U L Z Q : Finset Site)
    (D : Finset White.Tag) (A : Finset Tag) (j : Tag) (E : Set Sample) (a : ℝ)
    (p : Sample) : Prop :=
  ∀ u v : Prior ((reference 2 Z).restrict (good E Z p)),
    let k := inner ν X U L Z Q D A p
    let m := trialResponse ν X U L Z D A j p
    divergence (reference 2 Q) (u.out k) (v.out k) ≤
      (1 - a) * bitCost (u.mean m) (v.mean m) +
        a * divergence ((reference 2 Z).restrict (good E Z p)) u.d v.d

def angleFee (ν : Channel.State) (X : ℝ) (U L P Q : Finset Site)
    (D : Finset White.Tag) (A : Finset Tag) (p : Sample) :=
  divergence (reference 2 Q) (nextDensity ν X U (L ∪ P) D A p Q)
    (nextDensity ν X U L D A p Q)

def trialFee (ν : Channel.State) (X : ℝ) (U L P : Finset Site)
    (D : Finset White.Tag) (A : Finset Tag) (j : Tag) (p : Sample) :=
  bitCost (prediction ν X U (L ∪ P) D A p j) (prediction ν X U L D A p j)

namespace Frame

variable (s : Frame ν U P L Z D A) (w : Screen U P Z A)

theorem row (e : Exclusion L Z D A E) (ha : 0 ≤ a) (hb : a ≤ 1)
    (hq : Q ⊆ U \ (L ∪ Z ∪ P)) (hi : Q ⊆ w.V) (hj : j.2.1 ⊆ w.V) (hn : j ∉ A)
    (hg : ∀ᵐ p ∂Magnetic.law ν X A, Compares ν X U L Z Q D A j E a p) :
    ∀ᵐ p ∂Magnetic.law ν X A, angleFee ν X U L P Q D A p ≤
      (1 - a) * trialFee ν X U L P D A j p +
        a * angleFee ν X U L P Z D A p + s.overhead E X p := by
  have hz : Disjoint Z Q :=
    (subset_sdiff.mp hq).2.symm.mono_left (subset_union_right.trans subset_union_left)
  have hu : Q ⊆ U \ (L ∪ Z) := hq.trans (sdiff_subset_sdiff (Subset.refl _) subset_union_left)
  filter_upwards [hg, s.inner_out w X hq hi, s.trial_mean w X hj hn] with p h hp hm
  let k := inner ν X U L Z Q D A p
  let m := trialResponse ν X U L Z D A j p
  have hk : Continuous k.uncurry := Magnetic.continuous_nextDensity ..
  have hk' : ∀ z x, 0 < k z x := fun _ _ => Magnetic.nextDensity_pos ..
  have ht : ∀ z, (∫ x, k z x ∂reference 2 Q) = 1 :=
    fun z => Magnetic.nextDensity_mass ν X U (L ∪ Z) D A (fill Z (p,z)) hu
  have hc : ∀ i, Continuous fun z => m z i := fun _ => Magnetic.continuous_prediction ..
  have hd : ∀ z i, |m z i| ≤ 1 / 4 := fun _ _ => Magnetic.prediction_bound ..
  have hr := (s.after.prior X p).unflag (s.before.prior X p) hk hk' ht hc hd ha hb
    (e.measurable_good p) (fun h₀ => h ((s.after.prior X p).given h₀)
      ((s.before.prior X p).given h₀))
  unfold k m at hr
  rw [hp, hm, s.before.inner_out X hz p, s.before.trial_mean X j p] at hr
  unfold overhead
  dsimp only
  simp only [← add_assoc]
  exact hr

end Frame

namespace Setting

variable (s : Setting ν U J P W L Z D A) (w : Screen U P Z A)

theorem row (e : Exclusion L Z D A E) (ha : 0 ≤ a) (hb : a ≤ 1)
    (hq : Q ⊆ U \ (L ∪ Z ∪ P)) (hi : Q ⊆ w.V) (hj : j.2.1 ⊆ w.V) (hn : j ∉ A)
    (hg : ∀ᵐ p ∂Magnetic.law ν X A, Compares ν X U L Z Q D A j E a p) :
    ∀ᵐ p ∂Magnetic.law ν X A, angleFee ν X U L P Q D A p ≤
      (1 - a) * trialFee ν X U L P D A j p +
        a * angleFee ν X U L P Z D A p + s.overhead E X p :=
  s.frame.row w e ha hb hq hi hj hn hg

end Setting

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Substitute
end
