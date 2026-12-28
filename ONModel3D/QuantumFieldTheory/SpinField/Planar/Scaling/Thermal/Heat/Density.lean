module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat.External

/-! Pointwise response of any fixed family of actual external
dipoles. Derivative estimates concern only the local heat average.
No differentiability of a temperature-dependent magnetic kernel or of
the external two-point profile is assumed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat.DipoleData

open Critical Collision Filter MeasureTheory Set NonGaussian
open Reheat (profile)

variable {ν : State} {S : LatticeFamily} {p : RealTest} {t : ℝ} {ℓ : ℕ → ℕ}
    {P Q : FieldLaw 2} {h : HeatedLimit ν S p (Unit.T ν) t ℓ Q P}

/-- A separation window and its fixed local derivative cost. -/
def Local (Y : ℝ → Set (DipoleData h)) (M : ℝ) : Prop :=
  ∀ j : ℕ, ∃ K > (0:ℝ), ∀ᶠ s : ℝ in atTop, ∀ d ∈ Y s,
    ∃ W, Window volume W d.z K s ∧ (3*t*d.y)⁻¹ ≤ K ∧
      Probe j (K * s ^ M) (localProbe volume W (d.density 0))

def point (d : DipoleData h) : ℝ := d.density 0 d.z

variable {Y : ℝ → Set (DipoleData h)} {M ε : ℝ}

theorem Local.budget (hy : Local Y M) (hν : IsFreeBoundaryState betaChi ν)
    (hS : IsRawField S) (hp : p ≠ 0) (hT : Tendsto (Unit.T ν) atTop atTop)
    (ht : 0 < t) (hg : Relative (profile P)) :
    Budget (fun s => point '' Y s) M := by
  let f (d : DipoleData h) := d.marking hν hS hp hT ht hg
  have hd : Marking.Dipoles P (fun s => f '' Y s) M := by
    intro j
    obtain ⟨K,hK,hk⟩ := hy j
    refine ⟨K,hK,?_⟩
    filter_upwards [hk] with s hs m hm
    obtain ⟨d,hd,rfl⟩ := hm
    exact ⟨_, radius_pos (sub_ne_zero.mpr d.separated), fun _ _ => rfl, hs d hd⟩
  have hb := hd.budget hν hS hp h hT ht.le hg
  simp only [Set.image_image] at hb
  exact hb

/-- The point bound at all sufficiently large radii for any positive
loss. Constants are uniform in the measured outer dipoles. -/
theorem Local.estimate (hy : Local Y M) (hν : IsFreeBoundaryState betaChi ν)
    (hS : IsRawField S) (hp : p ≠ 0) (hT : Tendsto (Unit.T ν) atTop atTop)
    (ht : 0 < t) (hg : Relative (profile P)) (he : 0 < ε) :
    Bound (fun s => point '' Y s) (-3+ε) :=
  (hy.budget hν hS hp hT ht hg).point he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat.DipoleData
