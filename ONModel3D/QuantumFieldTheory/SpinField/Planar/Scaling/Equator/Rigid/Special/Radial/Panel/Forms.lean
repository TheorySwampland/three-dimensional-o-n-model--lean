module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Cylinder.Linear
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-! Combine the two cap and side integrals. A positive reading is
needed only on the open slab, with no value prescribed at the cut. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Panel

open MeasureTheory Set
open Cylinder (cap side Regular EdgeBound edge sidePrice)

variable {q d : ℝ} {F G U V : ℝ → ℂ → Fin 3 → ℂ} {M N : ℝ}

def boundary (q d : ℝ) (F G : ℝ → ℂ → Fin 3 → ℂ) : ℂ :=
  cap q d F - cap q d G + Cylinder.side q d F + Cylinder.side q d G

theorem boundary_add (hq : 0 < q) (hd : 0 < d)
    (hF : Cylinder.Regular q d F) (hG : Cylinder.Regular q d G) (hU : Cylinder.Regular q d U) (hV : Cylinder.Regular q d V)
    (hf : EdgeBound q d F M) (hg : EdgeBound q d G M)
    (hu : EdgeBound q d U N) (hv : EdgeBound q d V N) :
    boundary q d (F+U) (G+V) = boundary q d F G + boundary q d U V := by
  unfold boundary
  rw [Cylinder.cap_add hq hd hF hU,Cylinder.cap_add hq hd hG hV,
    Cylinder.side_add hq hd hF hU hf hu,Cylinder.side_add hq hd hG hV hg hv]
  abel

theorem boundary_smul (q d : ℝ) (a : ℂ) (F G : ℝ → ℂ → Fin 3 → ℂ) :
    boundary q d (a • F) (a • G) = a • boundary q d F G := by
  simp only [boundary,Cylinder.cap_smul,Cylinder.side_smul,smul_add,smul_sub]

private theorem components {f : ℝ → ℂ → Fin 3 → ℝ}
    (he : ∀ τ ∈ Ioc 0 (9*d/8), ∀ z i, F τ z i = (f τ z i : ℂ)) :
    cap q d F = Complex.ofReal (cap q d f) ∧ Cylinder.side q d F = Complex.ofReal (Cylinder.side q d f) := by
  rw [← Cylinder.cap_real,← Cylinder.side_real]
  unfold cap Cylinder.side
  constructor
  · refine setIntegral_congr_fun measurableSet_Ioc fun τ hτ => ?_
    simp only [he τ hτ]
  refine setIntegral_congr_fun measurableSet_Ioc fun τ hτ => ?_
  simp only [edge,he τ hτ]

theorem boundary_real {f g : ℝ → ℂ → Fin 3 → ℝ}
    (he : ∀ τ ∈ Ioc 0 (9*d/8), ∀ z i, F τ z i = (f τ z i : ℂ) ∧ G τ z i = (g τ z i : ℂ)) :
    boundary q d F G = ((cap q d f - cap q d g + Cylinder.side q d f + Cylinder.side q d g : ℝ) : ℂ) := by
  obtain ⟨h₁,h₂⟩ := components (q := q) (d := d) fun τ hτ z i => (he τ hτ z i).1
  obtain ⟨h₃,h₄⟩ := components (q := q) (d := d) fun τ hτ z i => (he τ hτ z i).2
  rw [boundary,h₁,h₂,h₃,h₄,Complex.ofReal_add,Complex.ofReal_add,Complex.ofReal_sub]

theorem boundary_bound (hq : 0 < q) (hd : 0 < d)
    (hf : EdgeBound q d F M) (hg : EdgeBound q d G M) {x : ℂ}
    (h : x + boundary q d F G = 0) :
    ‖x - (cap q d G - cap q d F)‖ ≤ 2*sidePrice q*M*d := by
  have he : x - (cap q d G - cap q d F) = -(Cylinder.side q d F + Cylinder.side q d G) := by
    rw [eq_neg_of_add_eq_zero_left h,boundary]
    abel
  rw [he,norm_neg]
  refine (norm_add_le ..).trans ?_
  exact (add_le_add (Cylinder.side_bound hq hd hf) (Cylinder.side_bound hq hd hg)).trans_eq
    (by ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Panel
end
