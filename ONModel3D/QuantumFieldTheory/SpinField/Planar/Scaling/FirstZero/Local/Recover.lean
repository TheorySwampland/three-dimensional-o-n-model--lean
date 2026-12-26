module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Identify.Definition
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Local.Detect
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Local.Degree
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Local.Interpolate
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Local.Persist

/-! At each visible point vary both slots of its source towards the
desired pair. Fixed interpolation nodes recover the term with only
the new slots. Localizing the marked linear functional then removes
the point window altogether. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Local

open Critical Collision Filter QFTInfra.Foundation
open scoped Topology

variable {μ η : FieldLaw 2} {D V : Set (Point 2)} {T : RealTest →ₗ[ℝ] RealTest}
    {Δ : ℝ} {A C : Source} {ε : ℝ} {x : Point 2} {g : ℕ → RealTest}

theorem Match.increment (h : Match μ η D T Δ) (ho : IsOpen D) (ha : SupportedIn D A)
    (he : Common μ η D T A ε) (hx : x ∈ D) (hv : OpenAt μ D A ε x)
    (hc : SupportedIn D C) (hg : Concentrates g x) (hi : ∀ j, Inside D (g j))
    {U : Ultrafilter ℕ} (hu : (U : Filter ℕ) ≤ atTop) (n : ℕ) :
    Tendsto (fun i => discrepancy μ η T C n (g i)) (U : Filter ℕ) (𝓝 0) := by
  obtain ⟨B,hb,hp,hv⟩ := hv
  refine top_limit (F := fun i t => discrepancy μ η T (B + t • C) n (g i))
    (fun i => discrepancy_top h.left h.right T B C n (g i)) ?_
  have ht := visible_add h.left h.unit h.lower h.upper (supported_of_patch ha hb).valid
    hc.valid hp hv
  filter_upwards [patch_add hb hc,ht] with t hb' hv'
  exact h.detect ho ha he hb' hv'.1 hx hv'.2 hg hi hu n

theorem Match.diagonal (h : Match μ η D T Δ) (ho : IsOpen D) (ha : SupportedIn D A)
    (he : Common μ η D T A ε) (hd : V ⊆ D) (hv : ∀ x ∈ V, OpenAt μ D A ε x) :
    Identify.Diagonal μ η V T := by
  intro C hc
  have hC : SupportedIn D C := fun i => ⟨(hc i).1,(hc i).2.1,(hc i).2.2.trans hd⟩
  refine coefficient_eq μ η T C ?_
  intro n
  by_contra hn
  obtain ⟨x,hx,g,c,hg,hc₀,hbound,hs⟩ := choose_small
    (fun f g _ _ => discrepancy_add h.left h.right T C n f g)
    (fun t _ f _ => discrepancy_smul μ η T C n t f) (hc.valid 0) hn
  have hx' := (hc 0).2.2 hx
  have hi : ∀ j, Inside D (g j) :=
    fun j => ⟨hg.window j,(hs j).trans (hC 0).2.2⟩
  have ht := h.increment ho ha he (hd hx') (hv x hx') hC hg hi
    (Ultrafilter.of_le atTop) n
  exact hc₀.not_ge ((ge_of_tendsto' ht.norm hbound).trans_eq norm_zero)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Local
