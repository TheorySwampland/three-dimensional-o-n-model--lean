module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Matrix.Comparison
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Contact.Fitted.Orientation
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Contact.Fitted.Orientation
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Rectangle.Pose

/-! A fixed placement of the thermal plane suffices to localize all
rotated windows for the common temperature sequence. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface

open Set Filter Real UniqueCFT.Entropy.Pulse UniqueCFT.Entropy.Sweep
open UniqueCFT.Geometry.Wedge
open Equator.Loop.Time
open Light (Index)
open Light.Ultra Light.Recover
open Lower.Contact (test test_fixed_subset rotated_window position_gap commutant_of_inner pullback_motion)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Ω : H} {M : Set ℂ → VonNeumannAlgebra H} {N : Net H}
    {t : ℕ → ℝ} {U : Ultrafilter ℕ} {V : Ultrafilter Index} {b : ℕ → Length.Band}

def FittedLocalization (b : ℕ → Length.Band) (Ω : H) (M : Set ℂ → VonNeumannAlgebra H) (t : ℕ → ℝ)
    (V : Ultrafilter Index) : Prop :=
  ∀ (ω : ℕ → Circle × ℂ), (∀ i, (ω i).2 ∈ cell) →
    ∃ W : H →ₗᵢ[ℂ] Space V Light.Wave.Layer, W Ω = vector V (state b) ∧
    ∀ {A : Set ℂ}, IsOpen A → Window A → ∀ P : Light.Patch,
      (∀ᶠ p in V, P.bits p ⊆ Light.Patch.total p) →
      (∃ δ : ℝ, 0 < δ ∧ ∀ᶠ p : Index in V, ∀ a ∈ test t ω A p.1 p.2.1, ∀ b,
        ‖position (ω p.1) b - position (ω p.1) a‖ ≤ exp (t p.1)*δ → b ∈ P p.1 p.2.1) →
      Localized V W P (M A)

theorem FittedLocalization.unit (h : FittedLocalization b Ω M t V) : ‖Ω‖ = 1 := by
  obtain ⟨W,hw,_⟩ := h (fun _ => (1,0)) (by simp [mem_cell])
  rw [← W.norm_map Ω,hw,norm_state]

theorem fitted_localization (ht : Tendsto t U atTop) (hV : (V : Filter Index) ≤ Light.mesh U)
    (hr : PlanarRigid Ω (planeNet N))
    (h : ∃ W : H →ₗᵢ[ℂ] Space V Light.Wave.Layer, W Ω = vector V (state b) ∧
      ∀ {A : Set ℂ}, IsOpen A → Window A → ∀ P : Light.Patch,
        (∀ᶠ p in V, P.bits p ⊆ Light.Patch.total p) →
        (∃ δ : ℝ, 0 < δ ∧ ∀ᶠ p : Index in V,
          ∀ a ∈ test t (fun _ => (1,0)) A p.1 p.2.1, ∀ b,
            ‖position (1,0) b - position (1,0) a‖ ≤ exp (t p.1)*δ → b ∈ P p.1 p.2.1) →
        Localized V W P (planeNet N A)) :
    FittedLocalization b Ω (planeNet N) t V := by
  obtain ⟨W,hW,hfixed⟩ := h
  intro ω hω
  obtain ⟨a,ha⟩ := Lower.Rectangle.pose_limit ω U
  obtain ⟨e,he,hrot⟩ := hr.rotate a
  let Z := W.comp e.toLinearIsometry
  have hZ : Z Ω = vector V (state b) := by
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

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface
end
