module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture.Mark.Saving.Penalty.High.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Chosen.Terminal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture.Mark.Delay.Whole

/-! First sum the marked words at each ordered pair, with the true
terminal overflow test. This only increases the endpoint window. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture.Mark.Saving.Penalty

open MeasureTheory Filter NonGaussian Bridge Bridge.Chain
open Long.Cone.Calm
open StatisticalMechanics.PhaseDiagram
open Scaling.Record
open Contact (Annulus clock)
open Current.Twist.Row.Aperture
open scoped ENNReal Classical

variable (b : Length.Band) {V : Annulus} {N j k v : ℕ} {τ : ℝ}
local notation "ν" => XY.freeState b
local notation "G" => Clock.graph b N

open Long.Cone.Order
open Prediction (observedSites)

def overflow (V : Annulus) (N j k : ℕ) (τ : ℝ) : Reading ↥(box N) :=
  fun r => ∑ x ∈ observedSites (box N) (Contact.region V j), Chosen.excess ν V j k τ x r

theorem overflow_measurable (V : Annulus) (N j k : ℕ) (τ : ℝ) :
    Measurable (overflow b V N j k τ) := by
  unfold overflow
  exact Finset.measurable_sum _ fun x _ => Chosen.measurable_excess ..

private theorem endpoint (hN : 2^j ≤ N) {X : Reading ↥(box N)} (hX : Measurable X)
    {f : Site × Site → ℝ≥0∞}
    (hf : ∀ a c : ↥(box N), f (a.val,c.val) ≤ ∫⁻ t, X (t 0) ∂Marked.law G 1 a c) :
    (∑ e ∈ Contact.window j, f e) ≤ final G (Chosen.ends j) [] (Chosen.ends j) X 1 := by
  rw [Chosen.window_sum hN]
  erw [final_law G hX,Chosen.ends,Chosen.sum_weight]
  refine Finset.sum_le_sum fun a _ => ?_
  rw [← Chosen.sum_weight]
  exact Finset.sum_le_sum fun c _ => mul_le_mul' le_rfl (hf a c)

theorem high_whole (hN : (V.C+2)*2^j ≤ N) :
    highMass b V N j k τ ≤ Delay.whole b j N (overflow b V N j k τ) := by
  let F (x : Site) (e : Site × Site) := ∑' w, highWord b V N j k τ e x w
  have h (x : Site) : (∑ e ∈ Length.ends (V.a/2) (V.A+V.a/2) j x, F x e) ≤
      ∑ e ∈ Contact.window j, F x e :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset ..) fun _ _ _ => zero_le
  rw [highMass,Delay.whole]
  simp only [ENNReal.tsum_mul_left,← Finset.mul_sum]
  apply mul_le_mul_right
  refine (Finset.sum_le_sum fun x _ => h x).trans ?_
  rw [Finset.sum_comm]
  refine endpoint b ((Nat.le_mul_of_pos_left _ (show 0 < V.C+2 by omega)).trans hN)
    (overflow_measurable ..) ?_
  intro a c
  rw [Contact.region,Chosen.site_sum (Chosen.box_in hN)]
  let T := observedSites (box N) (Contact.region V j)
  have hm (x : ↥(box N)) (_ : x ∈ T) : Measurable fun t : History ↥(box N) =>
      Chosen.excess ν V j k τ x (t 0) :=
    (Chosen.measurable_excess ..).comp (measurable_pi_apply 0)
  unfold overflow
  rw [lintegral_finsetSum _ hm]
  refine Finset.sum_le_sum fun x _ => le_of_eq ?_
  have he : a.val ∈ box N ∧ c.val ∈ box N ∧ x.val ∈ box N :=
    ⟨a.property,c.property,x.property⟩
  simp only [F,highWord,dite_eq_left he]
  exact Marked.law_total G 1 a c (Chosen.measurable_excess ν V j k τ x)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture.Mark.Saving.Penalty
end
