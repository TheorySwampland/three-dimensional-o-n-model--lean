module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Conserved.Triple.Adjacent
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity

/-! Explicit projections keep each constituent in every stable subspace, including an orthogonal kernel of magnetic matrix elements. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Conserved.Triple

open StressTensor.Unitarity
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (A : Angular E) {s : ℝ}


def weight (s : ℝ) := s*(s+1)

namespace Adjacent
variable {S T J : Module.End ℝ E} (h : Adjacent S T J) {x : E}

def low (J : Module.End ℝ E) (s : ℝ) (x : E) := J (J x) - (s+1) • J x
def mid (J : Module.End ℝ E) (s : ℝ) (x : E) := J (J x) - J x - weight s • x
def high (J : Module.End ℝ E) (s : ℝ) (x : E) := J (J x) + s • J x

include h
theorem low_spin (hx : S x = weight s • x) :
    T (low J s x) = weight (s-1) • low J s x := by
  simp only [h.diff,low,map_sub,map_smul,h.commute,hx,h.cubic]
  unfold weight
  module

theorem mid_spin (hx : S x = weight s • x) :
    T (mid J s x) = weight s • mid J s x := by
  simp only [h.diff,mid,map_sub,map_smul,h.commute,hx,h.cubic]
  module

theorem high_spin (hx : S x = weight s • x) :
    T (high J s x) = weight (s+1) • high J s x := by
  simp only [h.diff,high,map_add,map_smul,h.commute,hx,h.cubic]
  unfold weight
  module

omit h in
theorem collect (J : Module.End ℝ E) (s : ℝ) (x : E) :
    (s*(s+1)*(2*s+1)) • x = (s+1) • low J s x - (2*s+1) • mid J s x + s • high J s x := by
  unfold low mid high weight
  module

theorem into (hs : 0 < s) (hx : S x = weight s • x) {W : Submodule ℝ E}
    (hW : ∀ t ∈ ({s-1,s,s+1} : Set ℝ), ∀ v, T v = weight t • v → v ∈ W) : x ∈ W := by
  have hz : s*(s+1)*(2*s+1) ≠ 0 := by positivity
  apply (Submodule.smul_mem_iff W hz).mp
  rw [collect J s x]
  exact W.add_mem (W.sub_mem (W.smul_mem _ (hW _ (by simp) _ (h.low_spin hx)))
    (W.smul_mem _ (hW _ (by simp) _ (h.mid_spin hx))))
    (W.smul_mem _ (hW _ (by simp) _ (h.high_spin hx)))

end Adjacent

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Conserved.Triple
end
