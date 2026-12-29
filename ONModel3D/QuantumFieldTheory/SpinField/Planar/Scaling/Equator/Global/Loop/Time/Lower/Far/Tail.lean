module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Far.Layer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Rectangle.Surface.Lift
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Contact.Far.Pullback
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! Approximate a full exterior observable using only bounded physical supports and vacuum cyclicity. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower

namespace Far

open Filter
open Light (Index Patch)
open Light.Ultra Light.Recover
open UniqueCFT.Entropy.PulseWord.Algebra (Cyclic Apart)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {U : Ultrafilter ℕ} {V : Ultrafilter Index} {P : Patch} {M B : VonNeumannAlgebra H}
    {W : H →ₗᵢ[ℂ] Space V Light.Wave.Layer} {Ω : H}

/-- The full exterior can be tested using bounded shells whenever the distant
part has arbitrarily small mutual information with the measured patch. -/
theorem remote_mem (hV : (V : Filter Index) ≤ Light.mesh U)
    (hP : ∀ᶠ p : Index in V, P p.1 p.2.1 ⊆ Plane.layer p.2.1)
    (hw : W Ω = vector V Light.Wave.state) (hc : Cyclic M Ω) (hd : Apart B M)
    (hl : Localized V W P M)
    (hs : ∀ η : ℝ, 0 < η → ∃ Q S : Patch,
      (∀ᶠ p : Index in V, Q p.1 p.2.1 ⊆ Plane.layer p.2.1 ∧ P.cost Q p ≤ η) ∧
      (∀ p, S.bits p = Patch.total p \ (P.bits p ∪ (P.remove Q).bits p)) ∧
      ∀ Z : operators Light.Wave.Layer, Light.Wave.On V S Z → pullback W (operator V Z) ∈ B)
    {Y : operators Light.Wave.Layer} (hY : Remote V P Y) :
    pullback W (operator V Y) ∈ B := by
  have hf : ∀ᶠ p in V, P.bits p ⊆ Patch.total p :=
    hP.mono fun _ hp => Plane.block_mono le_rfl hp
  obtain ⟨L,hL⟩ := Y.property
  have hL₀ : 0 ≤ L := (norm_nonneg _).trans (hL (0,0,0))
  refine lift_mem hV hf hw hc hd hl hY ⟨L,?_⟩
  intro ε hε
  let δ := ε/(2*(L+1))
  have hδ : 0 < δ := by unfold δ; positivity
  obtain ⟨Q,S,hQ,hS,hB⟩ := hs ((δ^2/4)^2/27) (by positivity)
  have he (p) : 2*δ*‖Y.val p‖ ≤ ε := by
    calc
      _ ≤ 2*δ*(L+1) := mul_le_mul_of_nonneg_left
        ((hL p).trans (le_add_of_nonneg_right zero_le_one)) (by positivity)
      _ = ε := by unfold δ; field_simp
  obtain ⟨Z,hZ,hn,happrox⟩ :=
    assemble (P := P) (Q := S) (V := V) (Y := Y) hL₀ hε.le (by
      filter_upwards [hP,hQ,hY] with p hp hq hy
      obtain ⟨Z,hz,hz',hv⟩ := finite_layer (P := P) (Q := Q) (p := p)
        (Finset.union_subset hp hq.1) (Y.val p) hy hδ.le hq.2 (he p) (hS p)
      exact ⟨Z,hz,hz'.trans (hL p),hv⟩)
  exact ⟨Z,hB Z hZ,(pull_norm W _).trans hn,happrox⟩

end Far

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower
end
