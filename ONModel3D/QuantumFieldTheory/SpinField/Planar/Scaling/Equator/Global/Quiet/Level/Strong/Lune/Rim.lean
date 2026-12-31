module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Strong.Lune.Annulus
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Biarc.Line
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cell.Face
import Mathlib.Tactic.Linarith

/-! The annulus controls the outer rim. On its interior, each
new rim of the intersection is a pair of arcs in a crossed window. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Strong.Lune

open Set Real Metric
open Loop (patch)
open Refined.Latitude (belt widths)
open Refined.Table (annulus innerRadius outerRadius)
open Corner.Shape (radius radius_pos radius_strict)
open Physical (thickness)
open scoped Pointwise

variable {θ r s t e b w h l a : ℝ} {z : ℝ × ℝ} {x y : ℂ}

open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Modular.Inclusion (Ground)
open UniqueCFT.Entropy.PulseWord.Algebra (Vacuum Cyclic chargeAt join)
open scoped ENNReal

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {ξ : ℝ → H} {X : H} {T C : ℝ}

local notation "𝓜" => planeNet G.net

open Refined.Cell (Seam)

theorem annulus_rim (m : Seamless 𝓜) (hz : z ∈ patch) :
    Seam 𝓜 (frontier (annulus z)) := by
  obtain ⟨hl,hu⟩ := Refined.Table.radii hz
  unfold annulus
  rw [← closure_ball (0:ℂ) hl.ne']
  exact Refined.Cell.rim_outside m (Refined.Cell.disk m _ (hl.trans hu))
    (Refined.Cell.disk m _ hl)

theorem intersection_rim (m : Seamless 𝓜) {A B : Set ℂ} (c : Crossed A B)
    (h : Seam 𝓜 (frontier (A ∪ B))) : Seam 𝓜 (frontier (A ∩ B)) := by
  obtain ⟨p,q,a,ha,hu⟩ := c.forth
  obtain ⟨r,s,b,hb,hv⟩ := c.back
  have ht := (Refined.Cell.circle m p ha).union (Refined.Cell.circle m q ha)
  have hs := (Refined.Cell.circle m r hb).union (Refined.Cell.circle m s hb)
  refine (h.union (ht.union hs)).mono m ?_ isClosed_frontier
  intro z hz
  have hn : z ∉ A ∩ B := fun hi => hz.2 (by rwa [(c.first.inter c.last).interior_eq])
  by_cases he : z ∈ A ∪ B
  · rcases he with he|he
    · exact .inr (.inl (hu z he (closure_mono inter_subset_right hz.1)
        (fun hi => hn ⟨he,hi⟩)))
    exact .inr (.inr (hv z he (closure_mono inter_subset_left hz.1)
      (fun hi => hn ⟨hi,he⟩)))
  exact .inl ⟨closure_mono (inter_subset_left.trans subset_union_left) hz.1,
    fun hi => he (interior_subset hi)⟩

theorem overlap_rim (m : Seamless 𝓜) (hz : z ∈ patch) :
    Seam 𝓜 (frontier (overlap z)) :=
  intersection_rim m (crossed hz) (by rw [total hz]; exact annulus_rim m hz)

theorem line_rim (m : Seamless 𝓜) (hr : Corner.Rotations G ξ) (w : ℝ) :
    Seam 𝓜 {x : ℂ | |x.re| = w} := by
  refine ((Biarc.line_re m hr w).union (Biarc.line_re m hr (-w))).mono m ?_
    (isClosed_eq Complex.continuous_re.abs continuous_const)
  rintro x (hx : |x.re| = w)
  rcases le_total 0 x.re with h|h
  · exact .inl ((abs_of_nonneg h).symm.trans hx)
  exact .inr (show x.re = -w by rw [← hx,abs_of_nonpos h,neg_neg])

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Strong.Lune
end
