module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat.WindowLimit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat.Word
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat.Assembly
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Heated

/-! Assemble the upper input directly from separated point readings of
the spin field on the given realization. There is no assumption relating
the limiting fourth moment to a pointwise integral. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat

open Critical Collision Filter MeasureTheory
open Infrared (Dipole Cubic)

variable {ν : ℕ → State} {z : UnitFn} {a : ℕ → Spacing} {r : ℝ}
  {S : LatticeFamily} {P : FieldLaw 2} {G : ℝ → ℝ} {H A : Dipole}
  {V : ℝ → Cubic → Shape → ℝ}

theorem Separated.positive (h : Separated A) (hG : Relative G) (s : Spacing)
    {u : Shape} (hu : u ∈ Kernel.region H A) : 0 < G (s.val * separation u) := by
  have hn : u.2.1 ≠ u.2.2 := fun he =>
    Set.disjoint_left.mp h.apart hu.2.1 (he.symm ▸ hu.2.2)
  exact hG.positive _ (mul_pos s.property (radius_pos (sub_ne_zero.mpr hn)))

/-- The limiting response of the inner word belongs to one fixed
magnetic class on all rotated windows. -/
def Readings (ν : ℕ → State) (z : UnitFn) (a : ℕ → Spacing)
    (r : ℝ) (hr : 0 < r) (H A : Dipole) (G : ℝ → ℝ)
    (V : ℝ → Cubic → Shape → ℝ) (F : ℝ → Set ℝ) : Prop :=
  ∀ᶠ s : ℝ in atTop, ∀ hs : 0 < s, ∀ γ : Cubic,
    Kernel.Magnetic ν z a ⟨r,hr⟩ ⟨s,hs⟩ (H.rotate γ) A G (V s γ) ∧
    ∀ u ∈ Kernel.region (H.rotate γ) A, V s γ u ∈ F s

theorem smearing_of_readings {F : ℝ → Set ℝ} (ha : Vanishing a) (hS : IsRawField S)
    (hp : HasFieldLimit atTop (fun n => law (ν n) S z (a n)) P)
    (hG : Relative G) (hH : H.Admissible) (hA : Separated A) (hr : 0 < r)
    (h : Readings ν z a r hr H A G V F) :
    Smearing P G H A r (fun s γ u => G (s * separation u) * V s γ u) F := by
  constructor
  · filter_upwards [h, eventually_gt_atTop 0] with s h' hs γ
    have hk : IsCompact (Kernel.region (H.rotate γ) A) :=
      (IsCompact.prod (hH.rotate γ).1.1 (hH.rotate γ).2.1).prod (IsCompact.prod hA.first hA.second)
    exact ((h' hs γ).1.pointLimit fun _ hu => hA.positive hG _ hu).formula hk ha hS hp
  · filter_upwards [h, eventually_gt_atTop 0] with s h' hs γ u hu
    have he : u ∈ Kernel.region (H.rotate γ) A :=
      ⟨⟨subset_tsupport _ (left_ne_zero_of_mul (left_ne_zero_of_mul hu)),
        subset_tsupport _ (right_ne_zero_of_mul (left_ne_zero_of_mul hu))⟩,
       ⟨subset_tsupport _ (left_ne_zero_of_mul (right_ne_zero_of_mul hu)),
        subset_tsupport _ (right_ne_zero_of_mul (right_ne_zero_of_mul hu))⟩⟩
    have hpos : 0 < G (s * separation u) := hA.positive hG ⟨s,hs⟩ he
    rw [mul_div_cancel_left₀ _ hpos.ne']
    exact (h' hs γ).2 u he

/-- The point and fixed-order hypotheses suffice for the same-temperature
source, with the actual smearing and its normalization proved above. -/
theorem source_of_readings {F : ℕ → ℝ → Set ℝ} {M : ℝ} {i : ℕ}
    {μ : State} {t : ℝ} {ℓ : ℕ → ℕ} (ha : Vanishing a) (hS : IsRawField S)
    (hp : HasFieldLimit atTop (fun n => law (ν n) S z (a n)) P)
    (hG : Relative G) (hH : H.Admissible) (hA : Separated A) (hr : 0 < r)
    (h : Readings ν z a r hr H A G V (F i))
    (hb : ∀ j, Bound (F j) M) (hf : ∀ j, ∀ δ : ℝ, 0 < δ → FixedOrder μ t ℓ F j δ) :
    Source μ t ℓ P G H A r :=
  ⟨F, M, i, _, smearing_of_readings ha hS hp hG hH hA hr h, hb, hf⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat
