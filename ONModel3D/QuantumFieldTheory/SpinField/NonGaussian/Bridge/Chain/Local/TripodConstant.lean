module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Local.Rank
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Local.Positive

/-! The one mark constant of a scaling limit. On windows which are symmetric in one plane the pairs of legs at the origin are a fixed multiple of the product of the legs, and the constant is the same for all such windows. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Local

open MeasureTheory Filter Set QFTInfra.Foundation Metric
open _root_.QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Lattice
open Harmonic.Pair (profile)
open scoped Topology
variable {ι : Type} {U : Ultrafilter ι} {v : ι → ℕ} {ν : ProbabilityMeasure (SpinConfiguration 2)} {η t L : ℝ}
  {a b : Point 2 → ℝ}

/-- The two inputs which make the limit readings a frame with a mirror at every scale. -/
structure Settled (ν : ProbabilityMeasure (SpinConfiguration 2)) (U : Ultrafilter ι) (v : ι → ℕ) : Prop where
  timed : ∀ t : ℝ, 0 < t → Timed (limitField ν U v t) t
  mirror : ∀ t : ℝ, 0 < t → Mirrored (limitField ν U v t) t

theorem Settled.frame (S : Settled ν U v) (W : World ν η U v) (ht : 0 < t) (hL : 64*t ≤ L) :
    Frame (limitField ν U v t) (belt t L) t := by
  refine limit_frame W belt_compact ⟨fun _ => 4*t,?_⟩ (fun q hq => hq.1) ht (S.timed t ht)
  change 4*t ≤ ‖(fun _ => 4*t : Point 2)‖ ∧ ‖(fun _ => 4*t : Point 2)‖ ≤ 16*L
  rw [pi_norm_const,Real.norm_of_nonneg (by positivity)]
  exact ⟨le_rfl,by linarith only [ht,hL]⟩

/-- A nonzero window which is symmetric in one plane and stays away from the origin. -/
def Folded (a : Point 2 → ℝ) : Prop := ∃ t L : ℝ, 0 < t ∧ 64*t ≤ L ∧ Even t L a

theorem Even.widen {t' L' : ℝ} (ha : Even t L a) (h₁ : t' ≤ t) (h₂ : L ≤ L') : Even t' L' a :=
  ⟨ha.continuous,ha.nonneg,fun q hq => ⟨by linarith only [(ha.inside q hq).1,h₁],(ha.inside q hq).2.trans h₂⟩,
    ha.fold,ha.nonzero⟩

theorem Folded.common (ha : Folded a) (hb : Folded b) : ∃ t L : ℝ, 0 < t ∧ 64*t ≤ L ∧ Even t L a ∧ Even t L b := by
  obtain ⟨t,L,ht,hL,h⟩ := ha
  obtain ⟨t',L',ht',hL',h'⟩ := hb
  refine ⟨min t t',max L L',lt_min ht ht',?_,h.widen (min_le_left ..) (le_max_left ..),
    h'.widen (min_le_right ..) (le_max_right ..)⟩
  have h₁ := min_le_left t t'
  have h₂ := le_max_left L L'
  linarith only [h₁,h₂,hL]

/-- One symmetric window. -/
theorem exists_folded : ∃ a : Point 2 → ℝ, Folded a := by
  refine ⟨fun q => max 0 (1-|‖q‖-2|),1/64,3,by norm_num,by norm_num,?_,fun q => le_max_left _ _,fun q hq => ?_,fun q => ?_,?_⟩
  · fun_prop
  · have h : 0 < 1-|‖q‖-2| := by
      by_contra hn
      exact hq (max_eq_left (not_lt.mp hn))
    have := abs_lt.mp (sub_pos.mp h)
    exact ⟨by linarith only [this.1],by linarith only [this.2]⟩
  · have : ‖fold q‖ = ‖q‖ := by
      simp only [Pi.norm_def]
      congr 1
      refine Finset.sup_congr rfl fun i _ => ?_
      by_cases hi : i = 0
      · subst hi; simp [fold]
      · simp [fold,Function.update_of_ne hi]
    simp only [this]
  · intro h
    have := congrFun h (fun _ => 2)
    simp only [Pi.zero_apply,pi_norm_const] at this
    norm_num at this

variable (W : World ν η U v) (S : Settled ν U v)
include W S

/-- All symmetric windows have the same constant. -/
theorem one_constant : ∃ α : ℝ, 0 < α ∧ ∀ a b, Folded a → Folded b → legsValue ν U v a b 0 = 2*α*
    ((gaze ν U v (fun _ : Unit => a) armLabel fun _ => 0)*(gaze ν U v (fun _ : Unit => b) armLabel fun _ => 0)) := by
  have key {a b : Point 2 → ℝ} (ha : Folded a) (hb : Folded b) :
      let A := fun c : Point 2 → ℝ => gaze ν U v (fun _ : Unit => c) armLabel fun _ => 0
      let J := fun c d : Point 2 → ℝ => legsValue ν U v c d 0/2
      0 < A a ∧ 0 < A b ∧ 0 < J a a ∧ J a a*A b^2 = J b b*A a^2 ∧ J a b*A a^2 = J a a*(A a*A b) := by
    obtain ⟨t,L,ht,hL,h₁,h₂⟩ := ha.common hb
    have h₀ : ‖(0:Point 2)‖ < t := by rwa [norm_zero]
    have la := (h₁.leg).weaken (show t ≤ 64*t by linarith only [ht])
    have lb := (h₂.leg).weaken (show t ≤ 64*t by linarith only [ht])
    have ja := limit_full W la la h₁.nonzero h₁.nonzero h₀
    have jb := limit_full W lb lb h₂.nonzero h₂.nonzero h₀
    have h := (S.frame W ht hL).rank (S.mirror t ht) hL h₁ h₂ ja jb
    simp only [field_J h₀,field_A h₀] at h ja
    exact ⟨leg_pos W la h₁.nonzero h₀,leg_pos W lb h₂.nonzero h₀,ja,h⟩
  obtain ⟨c,hc⟩ := exists_folded
  obtain ⟨A₀,-,J₀,-⟩ := key hc hc
  refine ⟨_,div_pos J₀ (pow_pos A₀ 2),fun a b ha hb => ?_⟩
  obtain ⟨Aa,Ab,Ja,-,h₂⟩ := key ha hb
  obtain ⟨-,-,-,h₁,-⟩ := key hc ha
  simp only at *
  have h₃ := pow_pos A₀ 2
  set x := gaze ν U v (fun _ : Unit => a) armLabel fun _ => 0
  set y := gaze ν U v (fun _ : Unit => b) armLabel fun _ => 0
  set z := gaze ν U v (fun _ : Unit => c) armLabel fun _ => 0
  have h₄ : legsValue ν U v a a 0/2 = legsValue ν U v c c 0/2/z^2*x^2 := by
    rw [div_mul_eq_mul_div,eq_div_iff h₃.ne']
    exact h₁.symm
  rw [h₄] at h₂
  have h₅ : legsValue ν U v a b 0/2 = legsValue ν U v c c 0/2/z^2*(x*y) := by
    refine mul_right_cancel₀ (pow_pos Aa 2).ne' (h₂.trans ?_)
    ring
  linarith only [h₅]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Local
end
