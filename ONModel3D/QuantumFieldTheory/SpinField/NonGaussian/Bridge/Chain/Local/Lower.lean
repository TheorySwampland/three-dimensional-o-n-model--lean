module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Local.Add

/-! Strict lower bounds for the words of two legs and of one arm by the pair profiles. In particular the arm of a nonzero window diverges with the magnetic profile at a coincidence. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Local

open MeasureTheory Filter Set QFTInfra.Foundation Threshold
open _root_.QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Lattice
open Harmonic (Label kernel)
open Harmonic.Limit (value)
open Harmonic.Pair (profile)
open Harmonic.Spatial (point index)
open Qualification (amplitude amplitude_pos)
open scoped Topology
variable {ι : Type} {U : Ultrafilter ι} {v : ι → ℕ} {ν : ProbabilityMeasure (SpinConfiguration 2)} {η t : ℝ}
  {a b : Point 2 → ℝ} {x y p q : Point 2}

/-- The limit of two legs at p and q which end at a double at x. -/
def tripod (ν : ProbabilityMeasure (SpinConfiguration 2)) (U : Ultrafilter ι) (v : ι → ℕ) (p q x : Point 2) : ℝ :=
  value ν (U:Filter ι) v crossLabel (Sum.elim ![p,q] fun _ => x)

theorem tripod_injective (h₁ : p ≠ q) (h₂ : p ≠ x) (h₃ : q ≠ x) :
    Function.Injective (Sum.elim ![p,q] fun _ : Unit => x) := by
  refine Sum.elim_injective.mpr ⟨fun i j hij => ?_,fun _ _ _ => rfl,fun i _ => by fin_cases i; exacts [h₂,h₃]⟩
  fin_cases i <;> fin_cases j
  · rfl
  · exact absurd hij h₁
  · exact absurd hij h₁.symm
  · rfl

variable (W : World ν η U v)
include W

theorem tripod_limit (h₁ : p ≠ q) (h₂ : p ≠ x) (h₃ : q ≠ x) :
    Tendsto (fun i => vertex ν (index (v i) p) (index (v i) q) (index (v i) x)/
      (axial ν (2^(v i))*amplitude ν (2^(v i)))) U (𝓝 (tripod ν U v p q x)) := by
  refine (W.joint.point crossLabel (tripod_injective h₁ h₂ h₃)).congr fun i => ?_
  refine Eq.trans ?_ (cross_kernel W.joint.free _ ![index (v i) p,index (v i) q] fun _ => index (v i) x)
  change kernel _ _ _ _ = kernel _ _ _ _
  congr 1
  funext j; rcases j with j | j
  · fin_cases j <;> rfl
  · rfl

theorem magnetic_limit (h : p ≠ x) : Tendsto (fun i => twoPoint ν (index (v i) p-index (v i) x)/axial ν (2^(v i))) U
    (𝓝 (profile ν (U:Filter ι) v .magnetic (p-x))) :=
  Harmonic.Pair.subtract W.joint .magnetic h (Harmonic.Spatial.grid_limit W.joint.grows tendsto_const_nhds)
    (Harmonic.Spatial.grid_limit W.joint.grows tendsto_const_nhds)

/-- The triangle of three legs which end at one double. -/
theorem tripod_triangle {u : Point 2} (h₁ : p ≠ q) (h₂ : p ≠ x) (h₃ : q ≠ x) (h₄ : p ≠ u) (h₅ : q ≠ u) (h₆ : u ≠ x) :
    tripod ν U v p q x*profile ν (U:Filter ι) v .magnetic (u-x) ≤
      tripod ν U v p u x*profile ν (U:Filter ι) v .magnetic (q-x) +
        tripod ν U v q u x*profile ν (U:Filter ι) v .magnetic (p-x) := by
  have hν := W.joint.free
  refine le_of_tendsto_of_tendsto' ((tripod_limit W h₁ h₂ h₃).mul (magnetic_limit W h₆))
    (((tripod_limit W h₄ h₂ h₆).mul (magnetic_limit W h₃)).add ((tripod_limit W h₅ h₃ h₆).mul (magnetic_limit W h₂)))
      fun i => ?_
  have hx := Threshold.axial_pos hν (2^(v i))
  have hB := amplitude_pos hν (2^(v i))
  have := vertex_triangle hν (index (v i) p) (index (v i) q) (index (v i) u) (index (v i) x)
  have h₇ := div_le_div_of_nonneg_right this (by positivity : 0 ≤ axial ν (2^(v i))*amplitude ν (2^(v i))*axial ν (2^(v i)))
  refine le_of_eq_of_le ?_ (h₇.trans_eq ?_)
  · field_simp
  · field_simp

theorem tripod_nonneg (h₁ : p ≠ q) (h₂ : p ≠ x) (h₃ : q ≠ x) : 0 ≤ tripod ν U v p q x :=
  Harmonic.Limit.nonneg W.joint crossLabel (tripod_injective h₁ h₂ h₃)

omit W in
theorem tripod_comm (p q x : Point 2) : tripod ν U v q p x = tripod ν U v p q x := by
  have h := value_relabel (ν := ν) (U := U) (v := v) (Equiv.sumCongr (Equiv.swap (0 : Fin 2) 1) (Equiv.refl Unit)) crossLabel
    (Sum.elim ![p,q] fun _ => x)
  have h₁ : crossLabel ∘ Equiv.sumCongr (Equiv.swap (0 : Fin 2) 1) (Equiv.refl Unit) = crossLabel := by
    funext j; rcases j with j | j; fin_cases j <;> rfl; rfl
  have h₂ : (Sum.elim ![p,q] fun _ : Unit => x) ∘ Equiv.sumCongr (Equiv.swap (0 : Fin 2) 1) (Equiv.refl Unit) =
      Sum.elim ![q,p] fun _ => x := by
    funext j; rcases j with j | j; fin_cases j <;> rfl; rfl
  rwa [h₁,h₂] at h

omit W in
/-- One leg as an integral. -/
theorem leg_integral (b : Point 2 → ℝ) (x : Point 2) : gaze ν U v (fun _ : Unit => b) armLabel (fun _ => x) =
    ∫ q, b q*value ν (U:Filter ι) v armLabel (Sum.elim (fun _ => q) fun _ => x) := by
  rw [gaze,← integral_unit]
  refine integral_congr_ae (.of_forall fun X => ?_)
  simp only [weighted,Fintype.prod_unique,Sum.elim_inl]

omit W in
/-- One arm as an integral. -/
theorem arm_integral (b : Point 2 → ℝ) (x y : Point 2) : gaze ν U v (fun _ : Unit => b) armLabels ![x,y] =
    ∫ q, b q*tripod ν U v x q y := by
  rw [gaze,← integral_unit]
  refine integral_congr_ae (.of_forall fun X => ?_)
  simp only [weighted,Fintype.prod_unique,Sum.elim_inl]
  let e : Unit ⊕ Fin 2 ≃ Fin 2 ⊕ Unit := ⟨Sum.elim (fun _ => .inl 1) ![.inl 0,.inr ()],
    Sum.elim ![.inr 0,.inl ()] fun _ => .inr 1,fun j => by rcases j with j | j; rfl; fin_cases j <;> rfl,
    fun j => by rcases j with j | j; fin_cases j <;> rfl; rfl⟩
  have h₁ : crossLabel ∘ e = armLabels := by funext j; rcases j with j | j; rfl; fin_cases j <;> rfl
  have h₂ : (Sum.elim ![x,X ()] fun _ : Unit => y) ∘ e = Sum.elim X ![x,y] := by
    funext j; rcases j with j | j; rfl; fin_cases j <;> rfl
  have h := value_relabel (ν := ν) (U := U) (v := v) e crossLabel (Sum.elim ![x,X ()] fun _ => y)
  rw [h₁,h₂] at h
  rw [h]
  rfl

omit W in
/-- Two legs as an integral. -/
theorem legs_integral (a b : Point 2 → ℝ) (x : Point 2) : legsValue ν U v a b x =
    ∫ X : Fin 2 → Point 2, a (X 0)*b (X 1)*tripod ν U v (X 0) (X 1) x := by
  rw [legsValue,gaze]
  refine integral_congr_ae (.of_forall fun X => ?_)
  simp only [weighted,Fin.prod_univ_two,Sum.elim_inl,Matrix.cons_val_zero,Matrix.cons_val_one,tripod]
  congr 2
  funext j; rcases j with j | j; fin_cases j <;> rfl; rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Local
end
