module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Placement
import Mathlib.Tactic.Linarith

/-! A fixed compact subset of the prescribed inner strip contains every
observation in the moving lattice strip once the mesh is fine enough. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Placement

open Critical Filter QFTInfra.Foundation StatisticalMechanics
open Stress.Fixed.Construction.Displacement.Report.Layer (rect)
open Stress.Fixed.Construction.Displacement.Report.Layer.Ramp (mem_rect)
open scoped Topology

variable {a : ℕ → Spacing} {e : ℕ → Site × Site} {u v : Point 2}

variable {n : ℕ → ℕ} {m M : ℕ} {δ : ℝ}

def thin (u v : Point 2) (δ : ℝ) :=
  inside u v ∩ {x | ∃ j, x j < u j + δ ∨ v j - δ < x j}

private def faces (u v : Point 2) (δ : ℝ) : Set (Point 2) :=
  {x | ∃ j, x j ≤ u j + δ/2 ∨ v j - δ/2 ≤ x j}

private theorem faces_closed (u v : Point 2) (δ : ℝ) : IsClosed (faces u v δ) := by
  rw [faces,Set.ofPred_exists]
  exact isClosed_iUnion_of_finite fun j =>
    (isClosed_le (continuous_apply j) continuous_const).union
      (isClosed_le continuous_const (continuous_apply j))

private theorem touches {b : Spacing} {p : Site × Site} {x : Site} {l k : ℕ}
    (hδ : 0 < δ) (h : Close b p u v (δ/2)) (hk : k ≤ l)
    (hl : 16*b.val*l ≤ δ) (hx : x ∉ rect (erode p (2*k))) :
    location b x ∈ faces u v δ := by
  have hp : 0 < b.val := b.property
  have he : b.val * ↑(2*k) ≤ δ/4 := by
    push_cast
    linarith only [hl,hδ,mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hk) hp.le]
  rw [eroded b] at hx
  obtain ⟨j,hj⟩ := not_forall.mp hx
  refine ⟨j,?_⟩
  by_contra hf
  obtain ⟨hf₁,hf₂⟩ := not_or.mp hf
  exact hj ⟨by linarith only [hf₁,he,(abs_lt.mp (h j).1).2],
    by linarith only [hf₂,he,(abs_lt.mp (h j).2).1]⟩

theorem inner_ring (ha : Vanishing a)
    (hu : Tendsto (fun i => location (a i) (e i).1) atTop (𝓝 u))
    (hv : Tendsto (fun i => location (a i) (e i).2) atTop (𝓝 v))
    (hn : Tendsto n atTop atTop)
    (hM : ∀ᶠ i in atTop, Layer.radius (a i) ≤ M * n i) (hm : 1 ≤ m)
    (hδ : 0 < δ) (hl : ∀ᶠ i in atTop, 16*(a i).val*n i ≤ δ) :
    ∃ U : Set (Point 2), IsCompact U ∧ U ⊆ thin u v δ ∧
      ∀ᶠ i in atTop, (↑(rect (erode (e i) (n i/m/2)) \
        rect (erode (e i) (2*(n i/m)))) : Set Site) ⊆ location (a i) ⁻¹' U := by
  obtain ⟨U,hU,hD,he⟩ := inner_compact ha hu hv hn hM hm
  refine ⟨U ∩ faces u v δ,hU.inter_right (faces_closed ..),?_,?_⟩
  · rintro x ⟨hx,j,hj⟩
    exact ⟨hD hx,j,hj.imp (fun h => by linarith only [h,hδ])
      (fun h => by linarith only [h,hδ])⟩
  filter_upwards [he,close hu hv (half_pos hδ),hl] with i hi h hl' x hx
  obtain ⟨hs,ht⟩ := Finset.mem_sdiff.mp hx
  exact ⟨hi hs,touches hδ h (Nat.div_le_self _ _) hl' ht⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Placement
end
