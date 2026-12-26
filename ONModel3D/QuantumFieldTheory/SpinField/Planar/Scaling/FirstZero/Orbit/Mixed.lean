module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Limit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Mixed.Polarization
import ONModel3D.QuantumFieldTheory.SpinField.Critical.Rotation.CutBound

/-! A common radius controls mixed collisions along the return. The
narrower bumps used to approximate a separated configuration can be
chosen after the sample and all individual positions have been fixed. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit

open Critical Collision Filter QFTInfra.Foundation
open Return (Tail)
open ConstructiveQFT.Model.Ising3D.ScalingLimit
  (IsUnitBumpAt unitBumpTest isUnitBumpAt_unitBumpTest)
open scoped Topology

variable {ν : State} {S : LatticeFamily} {z : UnitFn} {Δ : ℝ}

theorem mixed_uniform_on {ι : Type*} {L : Filter ι} {V : ι → Tail} {F : Tail → FieldLaw 2}
    (h : ∀ U, Snapshot ν S z (F U) U) {U} (ht : Tendsto V L (𝓝 U))
    (k : ℕ) {x y : Point 2} (hxy : x ≠ y)
    (hr : Tendsto (fun i => reading (F (V i)) k x y) L (𝓝 (reading (F U) k x y)))
    {ε : ℝ} (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ i in L, ∀ P N : Fin k → Point 2, Function.Injective (Sum.elim P N) →
      (∀ j, dist (P j) x < δ) → (∀ j, dist (N j) y < δ) →
      dist (kernel (V i) ν z P N) (reading (F U) k x y) < ε := by
  obtain ⟨η,hη,hm⟩ := mixed_tolerance k (reading (F U) k x y) (half_pos he)
  obtain ⟨δ,hδ,hb⟩ := repeated_uniform_on h ht k hxy hr hη
  refine ⟨δ/2,half_pos hδ,?_⟩
  filter_upwards [hb] with i hi P N hinj hp hn
  obtain ⟨ρ,hρ,hc⟩ := close_kernel_on (h (V i)) hinj (half_pos he)
  let r := min ρ (δ/2)
  have hpos : 0 < r := lt_min hρ (half_pos hδ)
  let f (a : Point 2) := unitBumpTest a r hpos
  have hf (a : Point 2) : IsUnitBumpAt (f a) a r := isUnitBumpAt_unitBumpTest _ _ _
  have hw {a b : Point 2} (ha : dist a b < δ/2) : IsUnitBumpAt (f a) b δ :=
    Rotation.recenter (hf a) ((add_le_add ha.le (min_le_right _ _)).trans_eq (add_halves δ))
  have h₁ := hc (f ∘ P) (f ∘ N) (fun j => (hf (P j)).mono (min_le_left _ _))
    (fun j => (hf (N j)).mono (min_le_left _ _))
  have h₂ := hm (h (V i)).regular hδ hi (f ∘ P) (f ∘ N)
    (fun j => hw (hp j)) (fun j => hw (hn j))
  rw [dist_comm] at h₁
  have hd := (dist_triangle _ _ _).trans_lt ((add_lt_add h₁ h₂).trans_eq (add_halves ε))
  rwa [dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, ← dist_eq_norm] at hd

theorem mixed_uniform {ι : Type*} {L : Filter ι} {V : ι → Tail} {F : Tail → FieldLaw 2}
    (h : ∀ U, Sample ν S z (F U) Δ U) {U} (ht : Tendsto V L (𝓝 U))
    (k : ℕ) {x y : Point 2} (hxy : x ≠ y)
    (hr : Tendsto (fun i => reading (F (V i)) k x y) L (𝓝 (reading (F U) k x y)))
    {ε : ℝ} (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ i in L, ∀ P N : Fin k → Point 2, Function.Injective (Sum.elim P N) →
      (∀ j, dist (P j) x < δ) → (∀ j, dist (N j) y < δ) →
      dist (kernel (V i) ν z P N) (reading (F U) k x y) < ε :=
  mixed_uniform_on (fun U => (h U).snapshot) ht k hxy hr he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit
