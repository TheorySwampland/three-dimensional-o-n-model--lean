module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Local.Sum
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Local.Total
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Local.Doublet

/-! The reading of a path with two marks as a sum over the sites of the marks and of the legs. The legs enter through all pairs of windows, and the sums over the sites converge in the scaling limit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Local

open MeasureTheory Filter Set QFTInfra.Foundation Threshold StatisticalMechanics.PhaseDiagram
open _root_.QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Lattice
open Harmonic.Spatial (point)
open Site (weigh walk weigh_swap walk_nonneg weigh_nonneg)
open Marks (powerTime dose ensemble dose_nonneg dose_cont ensemble_integrable ensemble_bound)
open scoped Topology ENNReal
variable {ι : Type} {U : Ultrafilter ι} {v : ι → ℕ} {ν : ProbabilityMeasure (SpinConfiguration 2)} {η t r δ : ℝ}
  {π φ χ ψ b : Point 2 → ℝ} {y z : Point 2}
open Harmonic.Pair (axisPoint)
variable {a : Bool → Point 2 → ℝ} {f g : Point 2 → ℝ}

section Finite
variable {I P K : Type} [Fintype I] [Fintype P] [Fintype K]

theorem comb_left (t : P → ℝ) (l : P → I → ℝ) (H : I → ℝ) : ∑ i, (∑ p, t p*l p i)*H i = ∑ p, t p*∑ i, l p i*H i := by
  simp only [Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun i _ => mul_assoc ..

theorem comb_right (t : K → ℝ) (u : I → ℝ) (H : K → I → ℝ) : ∑ i, u i*∑ q, t q*H q i = ∑ q, t q*∑ i, u i*H q i := by
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun i _ => mul_left_comm ..

theorem comb_pair (t : P → ℝ) (l : P → I → ℝ) (R : I → I → ℝ) :
    ∑ i, (∑ p, t p*l p i)*∑ j, (∑ q, t q*l q j)*R i j = ∑ k : P × P, t k.1*t k.2*∑ i, l k.1 i*∑ j, l k.2 j*R i j := by
  rw [Fintype.sum_prod_type,comb_left]
  refine Finset.sum_congr rfl fun p _ => ?_
  simp only [comb_left]
  rw [comb_right,Finset.mul_sum]
  exact Finset.sum_congr rfl fun q _ => (mul_assoc ..).symm
end Finite

/-- A path from a to b through a mark in φ and the fixed site x. -/
theorem word_sum (Λ : Finset Site) (n : ℕ) (φ f g : Point 2 → ℝ) (x : ↥Λ) :
    reading Λ ν n ![φ,f,g] mixedLabel (fun _ => x) = ∑ y, inside Λ (mark ν n φ) y*∑ i, inside Λ (leg ν n f) i *
      ∑ j, inside Λ (leg ν n g) j*Sector.residual (freeGraph betaChi_pos.le Λ) 1 (Pi.single i 1+Occupation.double y) (Pi.single j 1+Occupation.double x) := by
  have hc (i j j' : ↥Λ) : pos mixedLabel (Sum.elim ![i,j,j'] fun _ => x) = Pi.single j 1+Occupation.double i ∧
      neg mixedLabel (Sum.elim ![i,j,j'] fun _ => x) = Pi.single j' 1+Occupation.double x := by
    constructor
    · simp [pos,mixedLabel,Lattice.up,Fin.sum_univ_three,Fintype.sum_sum_type,Occupation.double,Occupation.unit]; ring
    · simp [neg,mixedLabel,Lattice.down,Lattice.up,Harmonic.Label.flip,Fin.sum_univ_three,Fintype.sum_sum_type,Occupation.double,Occupation.unit]; ring
  rw [reading]
  simp only [sum_cons,sum_none,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun j' _ => ?_
  rw [Fin.prod_univ_three,← mul_assoc,← mul_assoc]
  exact congrArg₂ (·*·) rfl (congrArg₂ (Sector.residual _ 1) (hc i j j').1 (hc i j j').2)

/-- A mark in φ against the fixed site x. -/
theorem circle_sum (Λ : Finset Site) (n : ℕ) (φ : Point 2 → ℝ) (x : ↥Λ) :
    reading Λ ν n (fun _ : Unit => φ) ringLabels (fun _ => x) =
      ∑ y, inside Λ (mark ν n φ) y*Sector.residual (freeGraph betaChi_pos.le Λ) 1 (Occupation.double y) (Occupation.double x) := by
  have hc (i : ↥Λ) : pos ringLabels (Sum.elim (fun _ => i) fun _ => x) = Occupation.double i ∧
      neg ringLabels (Sum.elim (fun _ => i) fun _ => x) = Occupation.double x := by
    constructor
    · simp [pos,ringLabels,Lattice.up,Occupation.double,Occupation.unit]; ring
    · simp [neg,ringLabels,Lattice.down,Lattice.up,Harmonic.Label.flip,Occupation.double,Occupation.unit]; ring
  rw [reading,← (Equiv.funUnique Unit ↥Λ).symm.sum_comp]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Fintype.prod_unique]
  exact congrArg₂ (·*·) rfl (congrArg₂ (Sector.residual _ 1) (hc i).1 (hc i).2)

/-- All paths from f to g with marks in π and φ. -/
def wordSum (Λ : Finset Site) (ν : ProbabilityMeasure (SpinConfiguration 2)) (n : ℕ) (π φ f g : Point 2 → ℝ) : ℝ :=
  ∑ x, inside Λ (mark ν n π) x*reading Λ ν n ![φ,f,g] mixedLabel fun _ => x

/-- All rings through marks in π and φ. -/
def circleSum (Λ : Finset Site) (ν : ProbabilityMeasure (SpinConfiguration 2)) (n : ℕ) (π φ : Point 2 → ℝ) : ℝ :=
  ∑ x, inside Λ (mark ν n π) x*reading Λ ν n (fun _ : Unit => φ) ringLabels fun _ => x

/-- The windows of the two marks. -/
def twin (Λ : Finset Site) (ν : ProbabilityMeasure (SpinConfiguration 2)) (n : ℕ) (π φ : Point 2 → ℝ) (j : Bool) : ↥Λ → ℝ :=
  inside Λ (mark ν n (cond j π φ))

theorem mixed_parts (Λ : Finset Site) (n : ℕ) (π φ : Point 2 → ℝ) (d : Bool → ℝ) (a : Bool → Point 2 → ℝ) :
    Panel.mixed (freeGraph betaChi_pos.le Λ) (∑ p, d p • inside Λ (leg ν n (a p))) 1 (twin Λ ν n π φ) Finset.univ 1 =
      (∑ k : Bool × Bool, d k.1*d k.2*wordSum Λ ν n π φ (a k.1) (a k.2))/2 := by
  rw [pair_words]
  refine congrArg (·/2) ?_
  have e : (∑ p, d p • inside Λ (leg ν n (a p))) = fun i => ∑ p, d p*inside Λ (leg ν n (a p)) i := funext fun i => by
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  simp only [e,comb_pair d (fun p => inside Λ (leg ν n (a p))),wordSum,word_sum]
  refine Eq.trans (Finset.sum_congr rfl fun x _ => congrArg _ (comb_right (fun k : Bool × Bool => d k.1*d k.2) _ _)) ?_
  exact comb_right (fun k : Bool × Bool => d k.1*d k.2) _ _

theorem ring_parts (Λ : Finset Site) (n : ℕ) (π φ : Point 2 → ℝ) :
    Panel.background (freeGraph betaChi_pos.le Λ) (twin Λ ν n π φ) Finset.univ 1 = circleSum Λ ν n π φ/2 := by
  rw [ring_words]
  refine congrArg (·/2) ?_
  simp only [circleSum,circle_sum]
  rfl

theorem site_unit (hν : IsFreeBoundaryState betaChi ν) (Λ : Finset Site) (n : ℕ) (F : ↥Λ → ℝ) :
    ∑ x, inside Λ (mark ν n π) x*F x =
      (∑ x : ↥Λ, π (point n x.val)*(F x/Qualification.amplitude ν (2^n)))/((2:ℝ)^n)^3 := by
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun x _ => ?_
  change π (point n x.val)/markUnit ν n*F x = _
  rw [markUnit]
  have h₁ := (Qualification.amplitude_pos hν (2^n)).ne'
  field_simp

variable (W : World ν η U v)
include W

theorem gaze_cross_continuous (hf : Leg t f) (hg : Leg t g) : ContinuousOn (fun p : Point 2 × Point 2 =>
    gaze ν U v ![f,g] crossLabels ![p.1,p.2]) {p | ‖p.1‖ < t ∧ ‖p.2‖ < t ∧ p.1 ≠ p.2} :=
  ((good_cross W hf hg).continuous W.joint.grows (spots_open _ _)).comp (continuous_pi fun j => by
    fin_cases j; exacts [continuous_fst,continuous_snd]).continuousOn fun _ hp => spots_two hp.1 hp.2.1 hp.2.2

theorem ring_two_continuous : ContinuousOn (fun p : Point 2 × Point 2 => ringValue ν U v (p.2-p.1))
    {p | ‖p.1‖ < t ∧ ‖p.2‖ < t ∧ p.1 ≠ p.2} :=
  (ring_continuous W).comp (continuous_snd.sub continuous_fst).continuousOn fun _ hp => sub_ne_zero.mpr hp.2.2.symm

/-- All paths with two marks in separated windows. -/
theorem word_limits (hπ : Spread r π) (h₀ : π ≠ 0) (hφ : Spread r φ) (hs : Far δ π φ) (hf : Leg t f) (hg : Leg t g) (hr : r < t)
    (hδ : 0 < δ) : (Integrable fun X => π X*∫ y, φ y*gaze ν U v ![f,g] crossLabels ![X,y]) ∧
      ∃ Λ₀ : ι → Finset Site, ∀ Λ : ι → Finset Site, (∀ᶠ i in U, Λ₀ i ⊆ Λ i) →
        Tendsto (fun i => wordSum (Λ i) ν (v i) π φ f g) U (𝓝 (∫ X, π X*∫ y, φ y*gaze ν U v ![f,g] crossLabels ![X,y])) := by
  have C := cast hπ h₀ hφ hφ hf hg hs hs hr hδ
  have hc (X : Point 2) (hX : X ∈ closure (Function.support π)) :
      ContinuousAt (fun X => ∫ y, φ y*gaze ν U v ![f,g] crossLabels ![X,y]) X := continuousAt_seq fun Y hY =>
    (window_limit (F := fun x y => gaze ν U v ![f,g] crossLabels ![x,y]) (gaze_cross_continuous W hf hg) (C.mark_closed hX 0) hr hδ
      ((C.closed hX).trans_lt hr) hY).2
  refine ⟨C.integrable hc,?_⟩
  obtain ⟨Λ₀,hΛ⟩ := furnish W C
  refine ⟨Λ₀,fun Λ h => ?_⟩
  obtain ⟨H⟩ := hΛ Λ h
  rw [← H.push,tendsto_map'_iff]
  refine (H.sweep C W.joint.grows (f := fun i x => reading (Λ i) ν (v i) ![φ,f,g] mixedLabel (fun _ => x)/
    Harmonic.norm ν (2^(v i)) (mixedLabel ∘ Sum.inr)) hc (fun X hX => integral_nonneg fun y => ?_)
      fun y X _ hs => H.mixed y X hs 0 0 1).congr fun i => ?_
  · by_cases hy : φ y = 0
    · exact (by rw [hy,zero_mul] : φ y*_ = 0).ge
    have hA := C.mark_closed hX 0
    exact mul_nonneg (hφ.nonneg y) ((good_cross W hf hg).nonneg W.joint (fun k => by fin_cases k; exacts [hf.nonneg,hg.nonneg])
      (spots_two ((C.closed hX).trans_lt hr) ((hφ.inside y hy).trans_lt hr) (hA.ne hδ hy).symm))
  · have n₁ : Harmonic.norm ν (2^(v i)) (mixedLabel ∘ Sum.inr) = Qualification.amplitude ν (2^(v i)) := by
      simp [Harmonic.norm,Harmonic.scale,mixedLabel,Harmonic.Label.unit]
    rw [Function.comp_apply,wordSum,site_unit W.joint.free,n₁]

/-- All rings with two marks in separated windows. -/
theorem circle_limits (hπ : Spread r π) (h₀ : π ≠ 0) (hφ : Spread r φ) (hs : Far δ π φ) (hf : Leg t f) (hr : r < t)
    (hδ : 0 < δ) : (Integrable fun X => π X*∫ y, φ y*ringValue ν U v (y-X)) ∧
      ∃ Λ₀ : ι → Finset Site, ∀ Λ : ι → Finset Site, (∀ᶠ i in U, Λ₀ i ⊆ Λ i) →
        Tendsto (fun i => circleSum (Λ i) ν (v i) π φ) U (𝓝 (∫ X, π X*∫ y, φ y*ringValue ν U v (y-X))) := by
  have C := cast hπ h₀ hφ hφ hf hf hs hs hr hδ
  have hc (X : Point 2) (hX : X ∈ closure (Function.support π)) :
      ContinuousAt (fun X => ∫ y, φ y*ringValue ν U v (y-X)) X := continuousAt_seq fun Y hY =>
    (window_limit (F := fun x y => ringValue ν U v (y-x)) (ring_two_continuous W) (C.mark_closed hX 0) hr hδ
      ((C.closed hX).trans_lt hr) hY).2
  refine ⟨C.integrable hc,?_⟩
  obtain ⟨Λ₀,hΛ⟩ := furnish W C
  refine ⟨Λ₀,fun Λ h => ?_⟩
  obtain ⟨H⟩ := hΛ Λ h
  rw [← H.push,tendsto_map'_iff]
  refine (H.sweep C W.joint.grows (f := fun i x => reading (Λ i) ν (v i) (fun _ : Unit => φ) ringLabels (fun _ => x)/
    Harmonic.norm ν (2^(v i)) (ringLabels ∘ Sum.inr)) hc (fun X hX => integral_nonneg fun y => ?_)
      fun y X _ hs => H.ring y X hs 0).congr fun i => ?_
  · by_cases hy : φ y = 0
    · exact (by rw [hy,zero_mul] : φ y*_ = 0).ge
    exact mul_nonneg (hφ.nonneg y) (Harmonic.Pair.profile_pos W.joint .double (sub_ne_zero.mpr ((C.mark_closed hX 0).ne hδ hy))).le
  · have n₁ : Harmonic.norm ν (2^(v i)) (ringLabels ∘ Sum.inr) = Qualification.amplitude ν (2^(v i)) := by
      simp [Harmonic.norm,Harmonic.scale,ringLabels,Harmonic.Label.unit]
    rw [Function.comp_apply,circleSum,site_unit W.joint.free,n₁]

/-- The connected paths with two marks in separated windows. -/
theorem crossed_integral (hπ : Spread r π) (h₀ : π ≠ 0) (hφ : Spread r φ) (hs : Far δ π φ) (hf : Leg t f) (hg : Leg t g)
    (hr : r < t) (hδ : 0 < δ) : ∫ X, π X*∫ y, φ y*crossValue ν U v f g X y =
      (∫ X, π X*∫ y, φ y*gaze ν U v ![f,g] crossLabels ![X,y])-(∫ X, π X*∫ y, φ y*ringValue ν U v (y-X))*pairing ν (U:Filter ι) v f g := by
  rw [← integral_mul_const,← integral_sub (word_limits W hπ h₀ hφ hs hf hg hr hδ).1
    ((circle_limits W hπ h₀ hφ hs hf hr hδ).1.mul_const _)]
  refine integral_congr_ae (.of_forall fun X => ?_)
  by_cases hX : π X = 0
  · simp only [hX,zero_mul,sub_zero]
  have hA := hφ.around hs hX
  have hX' := (hπ.inside X hX).trans_lt hr
  have i₁ := (window_limit (F := fun x y => gaze ν U v ![f,g] crossLabels ![x,y]) (gaze_cross_continuous W hf hg) hA hr hδ hX'
    (tendsto_const_nhds (f := atTop))).1
  have i₂ := (window_limit (F := fun x y => ringValue ν U v (y-x)) (ring_two_continuous W) hA hr hδ hX' (tendsto_const_nhds (f := atTop))).1
  simp only
  rw [mul_assoc,← mul_sub,← integral_mul_const,← integral_sub i₁ (i₂.mul_const _)]
  refine congrArg _ (integral_congr_ae (.of_forall fun y => ?_))
  simp only [crossValue]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Local
end
