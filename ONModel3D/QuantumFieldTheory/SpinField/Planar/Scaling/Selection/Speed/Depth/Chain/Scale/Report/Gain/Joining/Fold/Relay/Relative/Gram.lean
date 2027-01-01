module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Relative.Accuracy
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! Recover the gate from the measured Gram matrix with a uniform bound on its real error. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Relative

open Filter Finset Real WordJet PowerSeries Network TreeJet TreeJet.Physical
open Critical MeasureTheory NonGaussian Stress.Fixed Stress.Fixed.Construction
open Recovery.Letter (Sensor)
open Network.Eliminate (low)
open Network.Eliminate.Wall (Test Outer erase row)
open scoped Classical Topology InnerProductSpace

local notation "Ω" => SpinConfiguration 2
variable {A I J κ : Type} [Fintype A] [Fintype I] [Fintype J] [Fintype κ] {L m n b : ℕ}
    {S : Finset Site} {ν : ProbabilityMeasure Ω}
    {R : Kernel (↥S → A) I} {T : Kernel (↥S → A) J} {P : Sensor A 0 L}
    {Q : Model (↥S → A)} {z : Site} {B : ℕ}
    {Λ : FieldLaw 2} {Δ d : ℝ} [FiniteDimensional ℝ (low Λ Δ d)]
    {e : OrthonormalBasis κ ℝ (low Λ Δ d)} {F : κ → Test m} {G : κ → Outer}
    {δ η M K A₀ C b₀ D q : ℝ}


variable {F₀ G₀ : κ → Menu (↥S → A)} {U : Set Site}
    {r ε H ξ : ℝ} {k : ℕ}

variable [MeasurableSpace A] [MeasurableSingletonClass A]

theorem Accuracy.gram (h : Accuracy ν P z F G F₀ G₀ δ)
    (he : Height.Effective e ν A₀ C b₀ B m F G) (hC : 0 ≤ C)
    (hν : IsFreeBoundaryState betaChi ν) (hm : Measured P ν Q)
    (hy : ∀ i, ∀ w, ((G₀ i).p w).Uses Uᶜ)
    (hz : ∀ i, ∀ w, ((F₀ i).p w).Uses U)
    (hx : ∀ i, ∀ w, ((F₀ i).p w).Housed P z m) (i j : κ) :
    |Cut.Lattice.gram ν F G i j - Q.mass ((G₀ i).observed * (F₀ j).observed)| ≤
      (2*C+1)*δ + δ*(A₀+δ) := by
  let X : Test m := ⟨(F₀ j).reading P z,(F₀ j).bounded,reading_local (hx j)⟩
  have h₁ : prediction (F j).val m ≤ A₀ :=
    (single_le_sum (s := univ) (f := fun k => prediction (F k).val m)
      (fun _ _ => prediction_nonneg ..) (mem_univ j)).trans he.columns
  have h₂ : prediction X.val m ≤ A₀+δ :=
    (physical_price (F j).property.1 X.property.1 (h.core j m le_rfl)).trans (add_le_add h₁ le_rfl)
  have h₃ := (entry_le he (F j-X) i).trans
    (mul_le_mul_of_nonneg_left (h.core j m le_rfl) (by positivity : 0 ≤ 2*C+1))
  have h₄ := (h.shell i X.val X.property.1 X.property.2).trans
    (mul_le_mul_of_nonneg_left h₂ h.positive)
  change |Eliminate.Wall.entry ν m (G i) (F j-X)| ≤ _ at h₃
  rw [map_sub] at h₃
  have hg := (G i).property
  have hz' := (G₀ i).bounded (P := P) (z := z)
  simp only [Pi.sub_apply,sub_mul] at h₄
  rw [integral_sub ((hg.mul X.property.1).integrable ν)
    ((hz'.mul X.property.1).integrable ν)] at h₄
  rw [observed_pair (z := z) hν hm _ _ (hy i) (hz j)]
  exact (abs_sub_le _ (Eliminate.Wall.entry ν m (G i) X) _).trans (add_le_add h₃ h₄)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Relative
end
