module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Cross.Integer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Cross.Row

/-! Include the normalization of the selected kernel before
shrinking the width, also for the true transpose on the return leg. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Cross

open Filter MeasureTheory StatisticalMechanics PhaseDiagram
open Function
open scoped Classical Topology InnerProductSpace
open Mixing (Resolution)
open Selection.Threshold (Fiber)
open Delete.Exterior (PlaneTest)

variable {ι : Type*} {l : Filter ι} {N u : ι → ℕ} {s : ℝ} {j : ℕ}
  {P : Fiber} {C : ℝ → Frame P l} {x : Resolution P} {D : P.E →L[ℝ] P.E}
  {χ ψ : P.Charge} {K : Family N Axial.width}

def Aligned (C : ℝ → Frame P l) (x : Resolution P) (D : P.E →L[ℝ] P.E)
    (K : Family N Axial.width) : Prop :=
  ∀ᶠ j : ℕ in atTop, ∀ m : ℤ, 3 ≤ m+j → ∀ u : ι → ℕ,
    Tendsto (fun i => (u i : ℝ) / N i) l (𝓝 ((2:ℝ)^m)) →
      Tendsto (fun i => dist (wave (u i) (sample K j i))
        ((C ((2:ℝ)^m)).lift i (D (x.state (m+j).toNat)))) l (𝓝 0)

theorem scaled {b : Board l N (Axial.width j)} {F : b.Action}
    {J : Board.Patch N (Axial.width j)} {T : ∀ i, Square.Map (size (Axial.width j) (N i))}
    (hs : 0 ≤ s) (hr : b.Resolves F x D) (hp : PlaneTest C b F x D) (hf : b.Fitted J T F)
    (he : ∀ i, K j i = (J i).scaled hs)
    (m : ℤ) (hm : 3 ≤ m+j) (hu : Tendsto (fun i => (u i : ℝ) / N i) l (𝓝 ((2:ℝ)^m))) :
    Tendsto (fun i => dist (wave (u i) (sample K j i))
      ((C ((2:ℝ)^m)).lift i (D ((rescale s x).state (m+j).toNat)))) l (𝓝 0) := by
  have ht := (integer hr hp hf m hm hu).const_mul ‖s‖
  rw [mul_zero] at ht
  refine ht.congr fun i => ?_
  change _ = dist (wave (u i) (read _ (K j i)))
    ((C ((2:ℝ)^m)).lift i (D (s • x.state (m+j).toNat)))
  rw [he,wave_scaled,map_smul,map_smul,dist_eq_norm,dist_eq_norm,← smul_sub,norm_smul]

variable (A : AdjointDisk P χ ψ l N) {R : Requirement P l N}

theorem align (h : ∀ᶠ j in atTop, Selected A R s j (K j))
    (hp : ∀ j b E, R j b E → PlaneTest C b b.signed A.x A.D) :
    Aligned C (rescale s A.x) A.D K := by
  filter_upwards [h] with j hj m hm u hu
  obtain ⟨b,E,J,T,hs,hx,_,hR,he,hf,_⟩ := hj
  exact scaled hs hx (hp j b E hR) hf he m hm hu

theorem align_back (h : ∀ᶠ j in atTop, Selected A R s j (K j))
    (hp : ∀ j b E, R j b E → E = D ∧ PlaneTest C b (b.conjugate b.signed) A.y E) :
    Aligned C (rescale s A.y) D (Axial.conjugate K) := by
  filter_upwards [h] with j hj m hm u hu
  obtain ⟨b,E,J,T,hs,_,hy,hR,he,hf,_⟩ := hj
  obtain ⟨rfl,hp'⟩ := hp j b E hR
  refine scaled hs hy hp' hf.dual ?_ m hm hu
  intro i
  change transpose (K j i) = _
  rw [he]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Cross
end
