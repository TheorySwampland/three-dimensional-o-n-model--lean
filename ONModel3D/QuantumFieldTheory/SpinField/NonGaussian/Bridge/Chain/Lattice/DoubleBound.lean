module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Lattice.Double

/-! The pair and vertex constants on a compact range of separated sites, collected at one scale of a long record. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Lattice

open MeasureTheory Filter Set QFTInfra.Foundation Threshold
open Harmonic.Limit (Joint)
open Harmonic.Scale (Gap)
open Qualification (amplitude amplitude_pos)
open Critical (mem_box_norm)
open scoped Topology
variable {ι : Type} {f : Filter ι} {v : ι → ℕ} {ν : ProbabilityMeasure (SpinConfiguration 2)}
  {η t : ℝ} {F : Critical.Spacing → SpinConfiguration 2 → Field 2}

/-- The basic pair and vertex constants on a compact range of separated sites. -/
structure Unitary (ν : ProbabilityMeasure (SpinConfiguration 2)) (n L : ℕ) (t c K : ℝ) : Prop where
  low : ∀ x ∈ box (L*2^n), ∀ y ∈ box (L*2^n), c*axial ν (2^n) ≤ twoPoint ν (x-y)
  charge : ∀ x ∈ box (L*2^n), ∀ y ∈ box (L*2^n), c*amplitude ν (2^n)^2 ≤ Charge.kernel ν (x-y)
  high : ∀ x y : Site, t*(2:ℝ)^n ≤ dist x y → twoPoint ν (x-y) ≤ K*axial ν (2^n)
  cap : ∀ x y : Site, t*(2:ℝ)^n ≤ dist x y → Charge.kernel ν (x-y) ≤ K*amplitude ν (2^n)^2
  vertex : ∀ a ∈ box (L*2^n), ∀ b ∈ box (L*2^n), ∀ x ∈ box (L*2^n), t*(2:ℝ)^n ≤ dist a x →
    t*(2:ℝ)^n ≤ dist b x → vertex ν a b x ≤ K*(axial ν (2^n)*amplitude ν (2^n))

theorem unitary_on {P : ℕ → Prop} (h : Joint ν η f v) (hw : Long.Profile.Scope ν η P)
    (hv : ∀ᶠ i in f, P (v i)) (hη : 0 < η) (hη' : η < 1/8)
    (ht : 0 < t) (L : ℕ) :
    ∃ c K : ℝ, 0 < c ∧ 0 < K ∧ ∀ᶠ i in f, Unitary ν (v i) L t c K := by
  have hν := h.free
  obtain ⟨c₁,hc₁,h₁⟩ := Harmonic.Pair.fixed_lower h .magnetic (2*L)
  obtain ⟨c₂,hc₂,h₂⟩ := Harmonic.Pair.fixed_lower h .double (2*L)
  obtain ⟨C,hC,hc⟩ := hw.control hν hη'
  obtain ⟨K₁,hK₁,h₃⟩ := separated_le_on hν hc hC (lt_min ht one_pos) (min_le_right t 1) (Fin 2)
  obtain ⟨K₂,hK₂,h₄⟩ := vertex_bound_on h hw hv hη hη' ht L
  refine ⟨min c₁ c₂,max K₁ K₂,lt_min hc₁ hc₂,lt_max_of_lt_right hK₂,?_⟩
  filter_upwards [h₁,h₂,h.grows.eventually h₃,h₄,hv] with i e₁ e₂ e₃ e₄ hs
  have hA := Threshold.axial_pos hν (2^(v i))
  have hB := amplitude_pos hν (2^(v i))
  have ha : Harmonic.Pair.reference ν .double (2^(v i)) = amplitude ν (2^(v i))^2 := by
    rw [sq]
    exact (Real.mul_self_sqrt (Charge.axial_nonneg hν _)).symm
  have hsub {x y : Site} (hx : x ∈ box (L*2^(v i))) (hy : y ∈ box (L*2^(v i))) : x-y ∈ box (2*L*2^(v i)) :=
    mem_box_norm.mpr ((norm_sub_le _ _).trans ((add_le_add (mem_box_norm.mp hx) (mem_box_norm.mp hy)).trans_eq
      (by push_cast; ring)))
  have hpair (b : Harmonic.Pair.Mode) {x y : Site} (hxy : t*(2:ℝ)^(v i) ≤ dist x y) :
      Harmonic.Pair.lattice ν b (x-y) ≤ max K₁ K₂*Harmonic.Pair.reference ν b (2^(v i)) := by
    have hr := Harmonic.Pair.ref_pos hν b (2^(v i))
    have hq := e₃ hs ![x,y] (gap_two ((mul_le_mul_of_nonneg_right (min_le_left t 1) (by positivity)).trans hxy))
      (Harmonic.Pair.labels b)
    rw [← div_le_iff₀ (Harmonic.norm_pos hν _ _)] at hq
    change Harmonic.kernel ν _ _ _ ≤ _ at hq
    rw [Harmonic.Pair.kernel_eq hν,div_le_iff₀ hr] at hq
    exact hq.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hr.le)
  refine ⟨fun x hx y hy => ?_,fun x hx y hy => ?_,fun x y hxy => hpair .magnetic hxy,fun x y hxy => ?_,
    fun a ha b hb x hx h₁ h₂ => ?_⟩
  · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) hA.le).trans (e₁ _ (hsub hx hy))
  · have := e₂ _ (hsub hx hy)
    rw [ha] at this
    exact (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)).trans this
  · have := hpair .double hxy
    rwa [ha] at this
  · exact (e₄ a ha b hb x hx h₁ h₂).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))

theorem unitary (h : Joint ν η f v) (hF : IsNormalized ν F) (hW : VanishingFourth ν F)
    (hη : 0 < η) (hη' : η < 1/8) (ht : 0 < t) (L : ℕ) :
    ∃ c K : ℝ, 0 < c ∧ 0 < K ∧ ∀ᶠ i in f, Unitary ν (v i) L t c K :=
  unitary_on h (Long.Profile.Scope.of_vanishing h.free hF hW hη hη') h.selected
    hη hη' ht L

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Lattice
end
