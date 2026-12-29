module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture.Mark.Saving.Penalty.Short
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture.Mark.Saving.Amplitude.Contact

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Saving.Stay.Refusal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Saving.Amplitude.Separation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Charge.Return
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Chosen.Overflow

/-! Apply the chronological comparison to the actual annulus and
the final occupation test on the finite free graph. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture.Mark.Saving.Penalty

open NonGaussian Bridge Scaling.Record
open StatisticalMechanics.PhaseDiagram
open Current.Twist.Row.Aperture
open Current.Twist.Row.Aperture.Saving
open Current.Twist.Row.Aperture.Saving.Stay
open Current.Twist.Row.Aperture.Saving.Amplitude
open scoped ENNReal Classical

variable {N j l : ℕ} {V : Contact.Annulus} {τ L R S : ℝ} {x : Cell N}

variable {b : Length.Band}

def fee (b : Length.Band) (V : Contact.Annulus) (j l : ℕ) (τ R S : ℝ) (x : Cell N)
    (U : Cell N × Cell N) :=
  initial b R (τ * Contact.clock (XY.freeState b) j) x U +
  (∑' w, Marked.read (Clock.graph b N) 1 U.1 U.2
    (fun t => if Chosen.Overflow (XY.freeState b) V j l τ t then ENNReal.ofReal (1-t x) else 0) w) +
  (∑' w, if Contact.Return x.val R S ((U.1.val,U.2.val),w) then
    Marked.read (Clock.graph b N) 1 U.1 U.2 (fun t => ENNReal.ofReal (1-t x)) w else 0)

theorem screen (hx : x.val ∈ Contact.region V j) (hL : L ≤ (2:ℝ)^(j-l))
    (hS : S ≤ (2:ℝ)^j) (hm : 0 ≤ τ * Contact.clock (XY.freeState b) j) :
    Screen (ball (N := N) x.val L) (ball x.val S)
      (separated x.val ((2:ℝ)^(j-l)) S (τ * Contact.clock (XY.freeState b) j))
      (Chosen.Overflow (XY.freeState b) V j l τ) (τ * Contact.clock (XY.freeState b) j) where
  nonneg := hm
  measurable := Chosen.measurable_overflow (XY.freeState b) V j l τ
  small := fun _ ht h1 ho => Amplitude.small_inside hx hL ht h1 ho
  accept := fun _ _ _ _ => Amplitude.separation hx hL hS hm

theorem one_fee (hx : x.val ∈ Contact.region V j) (hL : L ≤ (2:ℝ)^(j-l))
    (hLS : L ≤ S) (hS : S ≤ (2:ℝ)^j) (hm : 0 ≤ τ * Contact.clock (XY.freeState b) j) (hR : 0 ≤ R)
    (U : Cell N × Cell N) :
    Cut.refusal (Clock.graph b N) (ball x.val L) (ball x.val S)
      (separated x.val ((2:ℝ)^(j-l)) S (τ * Contact.clock (XY.freeState b) j)) x U ≤
    fee b V j l τ R S x U := by
  refine refusal_price (Clock.graph b N) (screen hx hL hS hm) (fun _ h => lt_of_lt_of_le h hLS)
    x U (Y := near x R) (fun w => Contact.Return x.val R S ((U.1.val,U.2.val),w)) ?_
  intro u v hu hv hn
  obtain ⟨ha,hb⟩ := Cover.suffix_out U hu hv hR hn
  exact ⟨fun i hi he => (ha i hi).not_ge (Finset.mem_filter.mp he).2,
    fun i hi he => (hb i hi).not_ge (Finset.mem_filter.mp he).2⟩

theorem two_fee (hx : x.val ∈ Contact.region V j) (hL : L ≤ (2:ℝ)^(j-l))
    (hLS : L ≤ S) (hS : S ≤ (2:ℝ)^j) (hm : 0 ≤ τ * Contact.clock (XY.freeState b) j) (hR : 0 ≤ R)
    (hs : S ≤ V.a/2 * 2^j) (U : Cell N × Cell N) (hU : U ∈ ends V N j x.val) :
    Amplitude.missed (Clock.graph b N) (ball x.val L) (ball x.val S)
      (separated x.val ((2:ℝ)^(j-l)) S (τ * Contact.clock (XY.freeState b) j)) x U ≤
    fee b V j l τ R S x U + fee b V j l τ R S x U.swap := by
  have ho : Out (ball x.val S) U := Amplitude.outside (x := x)
    (by rw [dist_self,zero_add]; exact hs) hU
  refine le_trans ?_ (add_le_add (one_fee hx hL hLS hS hm hR U)
    (one_fee hx hL hLS hS hm hR U.swap))
  exact Cut.refusal_le (Clock.graph b N) measurable_separated (fun _ h => lt_of_lt_of_le h hLS) ho x

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture.Mark.Saving.Penalty
end
