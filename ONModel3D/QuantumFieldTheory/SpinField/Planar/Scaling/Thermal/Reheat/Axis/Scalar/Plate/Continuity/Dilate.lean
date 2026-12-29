module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Family
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Action
import Mathlib.Tactic.Ring

/-! The differentiated tensor has degree four in its actual probe
Gram. Dilation transfers continuity of its diagonal norm to every
strictly positive time on the same heated cluster. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Plate

open Critical
open Infrared (cluster)
open scoped InnerProductSpace

theorem vector_norm_rescaled {S : LatticeFamily} {Q : FieldLaw 2} {η c C r t D D' : ℝ}
    {B : Reflection Q} {B' : Reflection (action (Real.log r) Q)} {F F' : Entries}
    (h : Bounds B F D) (h' : Bounds B' F' D')
    (hS : IsRawField S) (hg : Growth η c C) (hη : 0 < η) (hc : 0 < c) (hC : 0 < C)
    (hQ : Q ∈ family S) (hr : 0 < r)
    (hd : ∀ u > (0:ℝ), ∀ p : Probe, divergence F' u p =
      ((r^4 * factor Q r p : ℝ):ℂ) * divergence F (r*u) (p.dilate r hr))
    (ht : 0 < t) : ‖h'.vector t‖ = r^4 * ‖h.vector (r*t)‖ := by
  have hp := (hg.orbit hη hc hC hS hQ).strict.positive r hr
  have hread (p : Probe) : ⟪h'.vector t,B'.vector p⟫_ℂ =
      ⟪((r^4:ℝ):ℂ) • h.vector (r*t),(factor Q r p : ℂ) • B.vector (p.dilate r hr)⟫_ℂ := by
    rw [(h'.property ht).2.2,inner_smul_left,inner_smul_right,Complex.conj_ofReal,
      (h.property (mul_pos hr ht)).2.2,hd t ht p,Complex.ofReal_mul,mul_assoc]
  have he := norm_eq_on_relabel (v := B'.vector) (w := B.vector)
    (Probe.surjective_dilate r hr) (factor_pos hp) (h'.property ht).1
    (B.span.smul_mem ((r^4:ℝ):ℂ) (h.property (mul_pos hr ht)).1)
    (Reflection.gram_dilate hS hg hη hc hC hQ r hr B B') hread
  rwa [norm_smul,Complex.norm_real,Real.norm_of_nonneg (by positivity : (0:ℝ) ≤ r^4)] at he

theorem continuous_vector_norm_sq
    {S : LatticeFamily} {P : FieldLaw 2} {G : ℝ → ℝ} {η c C D : ℝ}
    (hS : IsRawField S) (hg : Growth η c C) (hc : 0 < c) (hC : 0 < C)
    (ho : Orbit P G η) (hsub : cluster P G ⊆ family S)
    (B : ∀ Q ∈ cluster P G, Reflection Q) (F : ∀ Q ∈ cluster P G, Entries)
    (H : ∀ Q hQ, Bounds (B Q hQ) (F Q hQ) D) (hd : ∀ Q hQ, RegularAtProbes (F Q hQ))
    (hh : ∀ Q hQ r, 0 < r → ∀ hR : action (Real.log r) Q ∈ cluster P G,
      Rescaled Q r (F Q hQ) (F (action (Real.log r) Q) hR))
    (h2 : Continuous (fun x : cluster P G => ‖(H x x.property).vector 2‖^2))
    (t : ℝ) (ht : 0 < t) :
    Continuous (fun x : cluster P G => ‖(H x x.property).vector t‖^2) := by
  let r := t/2
  have hr : 0 < r := half_pos ht
  have hrt : r*2 = t := by dsimp only [r]; ring
  let s (x : cluster P G) : cluster P G :=
    ⟨action (Real.log r) x,ho.invariant x.property (Real.log r)⟩
  have hs : Continuous s :=
    (continuousOn_iff_continuous_domRestrict.mp (ho.continuousOn_action (Real.log r))).subtype_mk
      (fun x => ho.invariant x.property (Real.log r))
  have he (x : cluster P G) : ‖(H x x.property).vector t‖^2 =
      ((r^4)^2)⁻¹ * ‖(H (s x) (s x).property).vector 2‖^2 := by
    have hn := vector_norm_rescaled (H x x.property) (H (s x) (s x).property)
      hS hg ho.strict.gap hc hC (hsub x.property) hr
      (divergence_dilate x r hr (hh x x.property r hr (s x).property) (hd x x.property))
      (by norm_num : (0:ℝ) < 2)
    rw [hrt] at hn
    rw [hn,mul_pow,inv_mul_cancel_left₀ (pow_ne_zero 2 (pow_ne_zero 4 hr.ne'))]
  rw [show (fun x : cluster P G => ‖(H x x.property).vector t‖^2) =
    (fun x => ((r^4)^2)⁻¹ * ‖(H (s x) (s x).property).vector 2‖^2) from funext he]
  exact continuous_const.mul (h2.comp hs)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Plate
end
