module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Weak.Setup
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Weak.Space
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Weak.Vector
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Weak.Iterate

/-! Take one weak limit per family in the same Hilbert space. Their
Gram matrix realizes the iterated limits, with the second radius
tending to its ultrafilter first. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Weak

open Filter
open scoped Topology InnerProductSpace

variable {I J : Type}

private theorem bounded_gram {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (w : J → E) {c : J → ℝ} (hw : ∀ i, ⟪w i,w i⟫_ℝ ≤ c i) :
    Window.Bounded c (fun i j => ⟪w i,w j⟫_ℝ) where
  pos T _ f b := by
    have hp := real_inner_self_nonneg (x := ∑ i, b i • w (f i))
    rw [sum_inner] at hp
    simp only [inner_sum, real_inner_smul_left] at hp
    simpa only [real_inner_smul_right, mul_assoc] using hp
  symm i j := real_inner_comm _ _
  bound := hw

theorem extract {D : I → ℝ} {K : I → I → ℝ} (h : Window.Bounded D K)
    (A : J → Ultrafilter ℝ) (X : J → ℝ → I) {c : J → ℝ}
    (hc : ∀ j, ∀ᶠ s in (A j : Filter ℝ), D (X j s) ≤ c j) :
    ∃ M : J → J → ℝ, Window.Bounded c M ∧ ∀ i j,
      Tendsto (fun t : ℝ × ℝ => K (X i t.1) (X j t.2))
        ((A i : Filter ℝ).curry (A j : Filter ℝ)) (𝓝 (M i j)) := by
  obtain ⟨E,_,_,_,v,hv⟩ := realize h
  have hb (j : J) : ∀ᶠ s in (A j : Filter ℝ), ⟪v (X j s),v (X j s)⟫_ℝ ≤ c j :=
    (hc j).mono fun s hs => (hv _ _).le.trans ((h.bound _).trans hs)
  choose w hw hw' using fun j => weak (A j) (f := fun s => v (X j s)) (hb j)
  refine ⟨_,bounded_gram w hw',fun i j => ?_⟩
  refine iterated (f := fun s t => K (X i s) (X j t)) (hw i (w j)) (Eventually.of_forall fun s => ?_)
  rw [real_inner_comm (w j)]
  exact (hw j (v (X i s))).congr' (Eventually.of_forall fun t => (hv _ _).trans (h.symm _ _))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Weak
