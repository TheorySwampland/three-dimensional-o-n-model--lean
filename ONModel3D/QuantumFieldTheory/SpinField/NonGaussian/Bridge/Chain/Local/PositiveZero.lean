module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Local.Compare
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Local.Lawful

/-! If two leg windows have a vanishing word at one double, then the word of two legs vanishes at every pair of distinct points of one window. This follows from continuity and from the triangle of three legs. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Local

open MeasureTheory Filter Set QFTInfra.Foundation
open _root_.QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Lattice
open Harmonic.Pair (profile)
open scoped Topology
variable {ι : Type} {U : Ultrafilter ι} {v : ι → ℕ} {ν : ProbabilityMeasure (SpinConfiguration 2)} {η t : ℝ}
  {a b : Point 2 → ℝ} {p q x : Point 2} (W : World ν η U v)
include W

/-- If a word of two legs vanishes, its integrand vanishes at every pair of distinct points of the windows. -/
theorem tripod_zero (ha : Leg t a) (hb : Leg t b) (hx : ‖x‖ < t) (h : legsValue ν U v a b x = 0) (hp : a p ≠ 0)
    (hq : b q ≠ 0) (hpq : p ≠ q) : tripod ν U v p q x = 0 := by
  obtain ⟨hi,he⟩ := legs_product W ha hb hx
  let f : Point 2 × Point 2 → ℝ := fun p => a p.1*b p.2*tripod ν U v p.1 p.2 x
  have hn : 0 ≤ᵐ[volume.prod volume] f := ae_off_diagonal.mono fun r hr => by
    change 0 ≤ a r.1*b r.2*tripod ν U v r.1 r.2 x
    by_cases h₁ : a r.1 = 0
    · rw [h₁,zero_mul,zero_mul]
    by_cases h₂ : b r.2 = 0
    · rw [h₂,mul_zero,zero_mul]
    exact mul_nonneg (mul_nonneg (ha.nonneg _) (hb.nonneg _)) (tripod_nonneg W hr (leg_ne ha h₁ hx) (leg_ne hb h₂ hx))
  have hf : f =ᵐ[volume.prod volume] 0 := (integral_eq_zero_iff_of_nonneg_ae hn hi).mp (he.symm.trans h)
  have hd := Measure.dense_of_ae hf
  let e : Point 2 × Point 2 → Fin 2 ⊕ Unit → Point 2 := fun r => Sum.elim ![r.1,r.2] fun _ => x
  have hc : Continuous e := continuous_pi fun j => by
    rcases j with j | j
    · fin_cases j; exacts [continuous_fst,continuous_snd]
    · exact continuous_const
  let O : Set (Point 2 × Point 2) := {r | r.1 ≠ r.2 ∧ r.1 ≠ x ∧ r.2 ≠ x}
  have hO : IsOpen O := (isOpen_ne_fun continuous_fst continuous_snd).inter
    ((isOpen_ne_fun continuous_fst continuous_const).inter (isOpen_ne_fun continuous_snd continuous_const))
  have hct : ContinuousOn (fun r : Point 2 × Point 2 => tripod ν U v r.1 r.2 x) O :=
    (W.joint.continuous crossLabel (W := {Y | Function.Injective Y}) fun _ hY => hY).comp hc.continuousOn
      fun r hr => tripod_injective hr.1 hr.2.1 hr.2.2
  have hcf : ContinuousOn f O := ((ha.continuous.comp continuous_fst).mul (hb.continuous.comp continuous_snd)).continuousOn.mul hct
  have hm : (p,q) ∈ O := ⟨hpq,leg_ne ha hp hx,leg_ne hb hq hx⟩
  by_contra hne
  have hv : f (p,q) ≠ 0 := mul_ne_zero (mul_ne_zero hp hq) hne
  have hw : ∀ᶠ r in 𝓝 (p,q), f r ≠ 0 := (hcf.continuousAt (hO.mem_nhds hm)).eventually_ne hv
  obtain ⟨r,hr,hr'⟩ := ((mem_closure_iff_frequently.mp (hd (p,q))).and_eventually hw).exists
  exact hr' hr

/-- The integrand then vanishes at every pair of distinct points of one window. -/
theorem tripod_zero_same (ha : Leg t a) (hb : Leg t b) (hb₀ : b ≠ 0) (hx : ‖x‖ < t) (h : legsValue ν U v a b x = 0)
    (hp : a p ≠ 0) (hq : a q ≠ 0) (hpq : p ≠ q) : tripod ν U v p q x = 0 := by
  have ho : IsOpen (Function.support b ∩ {w | w ≠ p}) := hb.continuous.isOpen_support.inter isOpen_ne
  have hn : (Function.support b ∩ {w | w ≠ p}).Nonempty :=
    (dense_compl_singleton p).inter_open_nonempty _ hb.continuous.isOpen_support (Function.support_nonempty_iff.mpr hb₀)
  obtain ⟨w,⟨hw₁,hw₂⟩,hw₃⟩ := (dense_compl_singleton q).inter_open_nonempty _ ho hn
  have hw₃' : w ≠ q := hw₃
  have px := leg_ne ha hp hx
  have qx := leg_ne ha hq hx
  have wx := leg_ne hb hw₁ hx
  have k := tripod_triangle W hpq px qx (Ne.symm hw₂) (Ne.symm hw₃') wx
  rw [tripod_zero W ha hb hx h hp hw₁ (Ne.symm hw₂),tripod_zero W ha hb hx h hq hw₁ (Ne.symm hw₃'),zero_mul,zero_mul,
    add_zero] at k
  have hG : 0 < profile ν (U:Filter ι) v .magnetic (w-x) := Harmonic.Pair.profile_pos W.joint .magnetic (sub_ne_zero.mpr wx)
  exact le_antisymm (nonpos_of_mul_nonpos_left k hG) (tripod_nonneg W hpq px qx)

theorem tripod_move (h₁ : p ≠ q) (h₂ : p ≠ x) (h₃ : q ≠ x) (h : Point 2) :
    tripod ν U v (p+h) (q+h) (x+h) = tripod ν U v p q x := by
  refine Eq.trans ?_ (value_move W.joint crossLabel (tripod_injective h₁ h₂ h₃) h)
  rw [tripod]
  congr 1
  funext j; rcases j with j | j
  · fin_cases j <;> rfl
  · rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Local
end
