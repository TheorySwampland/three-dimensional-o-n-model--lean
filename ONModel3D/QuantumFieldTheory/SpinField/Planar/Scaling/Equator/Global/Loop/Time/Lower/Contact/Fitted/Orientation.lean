module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Contact.Fitted.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Contact.Orientation.Lattice
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Rectangle.Pose
public import UniqueCFT.Entropy.Contact.Covariance
public import UniqueCFT.Entropy.Pulse.Net
import UniqueCFT.Entropy.Planar.Development

/-! Fixed-orientation recovery extends to all placements by the limiting rotation. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Contact

open Set Filter Real UniqueCFT.Entropy.Pulse UniqueCFT.Entropy.Sweep
open UniqueCFT.Geometry.Wedge
open UniqueCFT.Geometry.Pulse (develop isOpen_develop)
open Light (Index Patch)
open Light.Ultra Light.Recover

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {N : Net H} {Ω : H} {t : ℕ → ℝ} {U : Ultrafilter ℕ} {V : Ultrafilter Index}

private theorem pullback_motion (e : Motion H) (T : H →L[ℂ] H) :
    pullback e.toLinearIsometry T = e.conjStarAlgEquiv.symm T := by
  apply ContinuousLinearMap.ext
  intro x
  apply ext_inner_left ℂ
  intro y
  rw [pullback_inner]
  change inner ℂ (e y) (T (e x)) = inner ℂ y (e.symm (T (e x)))
  rw [← e.inner_map_map y (e.symm (T (e x))),e.apply_symm_apply]

private theorem commutant_of_inner {A : Set ℂ} (hA : IsOpen A) {T : H →L[ℂ] H}
    (h : ∀ D : Set ℂ, IsOpen D → IsCompact (closure D) → closure D ⊆ A →
      T ∈ (planeNet N D).commutant) : T ∈ (planeNet N A).commutant := by
  let K : VonNeumannAlgebra H :=
    { toStarSubalgebra := StarSubalgebra.centralizer ℂ ({T} : Set (H →L[ℂ] H))
      centralizer_centralizer' := by simp }
  have hle : planeNet N A ≤ K := by
    rw [planeNet_open N hA]
    apply N.generate _ _ (isOpen_develop hA)
    intro p hp
    obtain ⟨D,hD,hK,hDA,hpD⟩ :=
      interior_development hA isCompact_singleton (singleton_subset_iff.mpr hp)
    refine ⟨develop D,isOpen_develop hD,hpD (mem_singleton p),?_⟩
    rw [← planeNet_open N hD]
    intro x hx
    change x ∈ StarSubalgebra.centralizer ℂ ({T} : Set (H →L[ℂ] H))
    apply (StarSubalgebra.mem_centralizer_iff ℂ).mpr
    intro y hy
    obtain rfl := mem_singleton_iff.mp hy
    exact ⟨(VonNeumannAlgebra.mem_commutant_iff.mp (h D hD hK hDA) x hx).symm,
      (VonNeumannAlgebra.mem_commutant_iff.mp (star_mem (h D hD hK hDA)) x hx).symm⟩
  apply VonNeumannAlgebra.mem_commutant_iff.mpr
  intro x hx
  exact ((StarSubalgebra.mem_centralizer_iff ℂ).mp (hle hx) T (mem_singleton T)).1.symm

/-- One fixed lattice realization suffices for the orientation-dependent
localization. The rotation may depend on the placement sequence. -/
theorem fitted_localization (ht : Tendsto t U atTop) (hV : (V : Filter Index) ≤ Light.mesh U)
    (hr : PlanarRigid Ω (planeNet N))
    (h : ∃ W : H →ₗᵢ[ℂ] Space V Light.Wave.Layer, W Ω = vector V Light.Wave.state ∧
      ∀ {A : Set ℂ}, IsOpen A → Window A → ∀ P : Patch,
        (∀ᶠ p in V, P.bits p ⊆ Patch.total p) →
        (∃ δ : ℝ, 0 < δ ∧ ∀ᶠ p : Index in V,
          ∀ a ∈ test t (fun _ => (1,0)) A p.1 p.2.1, ∀ b,
            ‖position (1,0) b - position (1,0) a‖ ≤ exp (t p.1)*δ → b ∈ P p.1 p.2.1) →
        Localized V W P (planeNet N A)) :
    FittedLocalization Ω (planeNet N) t V := by
  obtain ⟨W,hW,hfixed⟩ := h
  intro ω hω
  obtain ⟨a,ha⟩ := Rectangle.pose_limit ω U
  obtain ⟨e,he,hrot⟩ := hr.rotate a
  let Z := W.comp e.toLinearIsometry
  have hZ : Z Ω = vector V Light.Wave.state := by
    change W (e Ω) = _
    rw [he,hW]
  refine ⟨Z,hZ,?_⟩
  intro A hA hAw P hP hmargin Y hY
  obtain ⟨δ,hδ,hmargin⟩ := hmargin
  apply commutant_of_inner hA
  intro D hD hK hDA
  let F := rotation a ⁻¹' D
  have hDwin : Window D := ⟨hD.measurableSet,hK.isBounded.subset subset_closure⟩
  have hFo : IsOpen F := hD.preimage (rotation a).continuous
  have hS := test_fixed_subset ht hω ha hDwin hA hAw hDA
  have hs : ∀ᶠ p : Index in V, test t (fun _ => (1,0)) F p.1 p.2.1 ⊆ test t ω A p.1 p.2.1 :=
    (Light.eventually_mesh.mpr (hS.mono fun _ hi => .of_forall fun n => .of_forall fun _ => hi n)).filter_mono hV
  have hF := hfixed hFo (rotated_window a hDwin) P hP ⟨δ,hδ,?_⟩ Y hY
  · rw [pullback_comp,pullback_motion]
    rw [show F = rotation a ⁻¹' D from rfl,hrot D hD hDwin.bounded,conjugate_commutant] at hF
    exact mem_conjugate.mp hF
  filter_upwards [hs,hmargin] with p hp hm x hx y hy
  rw [position_gap (ω p.1)] at hy
  exact hm x (hp hx) y hy

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Contact
end
