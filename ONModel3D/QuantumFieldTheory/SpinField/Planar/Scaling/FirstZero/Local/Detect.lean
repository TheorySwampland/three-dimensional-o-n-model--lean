module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Local.Center
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Local.Linear
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Local.Track

/-! If the second response is small, the mean with a visible sequence
has a nonzero response. Subtraction gives the second identity. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Local

open Critical Collision Pencil Filter QFTInfra.Foundation
open scoped Topology

variable {μ η : FieldLaw 2} {D : Set (Point 2)} {T : RealTest →ₗ[ℝ] RealTest}
    {Δ : ℝ} {A B : Source} {ε : ℝ} {x : Point 2} {g : ℕ → RealTest}

private theorem mean_visible (hm : RegularLaw μ) (hb : Valid B)
    {f g : RealTest} (hf : Window f) (hg : Window g) {c : ℝ} {w : ℂ}
    (hf' : c ≤ ‖response μ B f w‖) (hg' : ‖response μ B g w‖ < c / 2) :
    c / 4 ≤ ‖response μ B ((1/2:ℝ) • (f + g)) w‖ := by
  rw [response_smul hm hb (window_add hf hg) (by norm_num : (0:ℝ) ≤ 1/2),
    response_add hm hb hf hg]
  simp only [Pi.add_apply]
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (by norm_num : (0:ℝ) < 1/2)]
  have he := norm_sub_le (response μ B f w + response μ B g w) (response μ B g w)
  rw [add_sub_cancel_right] at he
  linarith only [he,hf',hg']

theorem Match.detect (h : Match μ η D T Δ) (ho : IsOpen D) (ha : SupportedIn D A)
    (he : Common μ η D T A ε) (hb : B ∈ patch D A ε) (hp : 0 < first μ B)
    (hx : x ∈ D) (hv : Visible μ B x)
    (hg : Concentrates g x) (hi : ∀ j, Inside D (g j))
    {U : Ultrafilter ℕ} (hu : (U : Filter ℕ) ≤ atTop) (n : ℕ) :
    Tendsto (fun j => discrepancy μ η T B n (g j)) (U : Filter ℕ) (𝓝 0) := by
  obtain ⟨f,c,hf,hf',hc,hf₀⟩ := hv.inside ho hx
  by_cases hn : ∀ᶠ j in (U : Filter ℕ), c / 2 ≤ ‖response μ B (g j) (position μ B)‖
  · exact h.marked ha he hb hp hg hi hu (half_pos hc) hn n
  have hsmall := Ultrafilter.eventually_not.mpr hn
  have hv₀ := h.marked ha he hb hp hf hf' hu hc (Eventually.of_forall hf₀) n
  have hv₁ := h.marked ha he hb hp (concentrates_mean hf hg)
    (fun j => ((hf' j).add (hi j)).smul (by norm_num)) hu (by positivity : 0 < c/4)
    (hsmall.mono fun j hj => mean_visible h.left (supported_of_patch ha hb).valid
      (hf.window j) (hg.window j) (hf₀ j) (lt_of_not_ge hj)) n
  have ht := (hv₁.const_mul 2).sub hv₀
  rw [mul_zero, sub_zero] at ht
  refine ht.congr fun j => ?_
  rw [discrepancy_smul, discrepancy_add h.left h.right]
  push_cast
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Local
