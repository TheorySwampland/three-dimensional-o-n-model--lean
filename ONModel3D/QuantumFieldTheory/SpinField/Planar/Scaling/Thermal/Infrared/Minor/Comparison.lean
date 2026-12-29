module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Separation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Initial
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Twist
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Heated
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Amplify

/-! Use a single constant for the initial price, the covariance and the
doubling of the original free wall along the heated sequence. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Minor

open Critical Critical.Interaction Filter

variable {ν : Collision.State} {S : LatticeFamily} {p : RealTest}
  {T : ℕ → ℝ} {q : ℝ} {u : ℕ → ℕ} {Q P : FieldLaw 2}
  {G : ℝ → ℝ} {H A : Dipole} {η : ℝ}

theorem comparison (h : HeatedLimit ν S p T q u Q P) (hS : IsRawField S)
    (hT : Tendsto T atTop atTop) (hq : 0 < q) (ht : Current.BoundedTwist)
    (hH : H.Admissible) (hi : H.Inside) (hA : A.Admissible) (ha : A.Distant)
    (ho : Reheat.Orbit P G η) :
    ∃ D ≥ (1:ℝ), Initial (h.lattice hS) G H D ∧ ∀ r, 1 ≤ r → ∀ s, r ≤ s →
      0 ≤ covariance P G H A r s ∧ covariance P G H A r s ≤ D * wallCost (h.lattice hS) G H r s ∧
      wallCost (h.lattice hS) G H r (2*s) ≤ D * wallCost (h.lattice hS) G H r s := by
  obtain ⟨C,hC,hc⟩ := h.pinning hS hT hq ht
  obtain ⟨D,hD,hm⟩ := h.initial hS hT hq hH hi ho
  have hl : HasFieldLimit atTop (fun i => (h.lattice hS i).field) P := h.heated
  have hβ : ∀ᶠ i in atTop, 0 ≤ (h.lattice hS i).β :=
    (h.strict.tendsto_atTop.eventually
      (eventually_temperature_mem NonGaussian.Threshold.betaChi_pos hT hq)).mono
        fun _ hi => hi.1.le
  obtain ⟨K,hk⟩ := separated_of_pinning ho hl hβ hA ha hC hc
  have hm' : Initial (h.lattice hS) G H (max D K) :=
    fun r hr s hs => (hm r hr s hs).mono fun _ hu => hu.trans (le_max_left ..)
  have hsep (s : ℝ) (hs : 1 ≤ s) :
      ∀ᶠ i in atTop, (h.lattice hS i).Separated G A s (max D K) :=
    (hk s hs).mono fun _ hi => hi.mono (le_max_right ..)
  have hD' := hD.trans (le_max_left D K)
  refine ⟨max D K,hD',hm',fun r hr s hs => ?_⟩
  have hr₀ := zero_lt_one.trans_le hr
  have hs₀ := hr₀.trans_le hs
  have hg := ho.strict.positive
  exact ⟨h.covariance_nonneg hS hT hq hH hA hr₀ hs₀ (hg _ hr₀).le (hg _ hs₀).le,
    hm'.compare hl hi ha.outside hD' h.strict.tendsto_atTop hsep hr hs⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Minor
