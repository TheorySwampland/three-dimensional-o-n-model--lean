module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Free.Multipole.Moment
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tier.Slice

/-!
# Three inverse powers and a bounded term

Only the monopole coefficient is common to all rays. The two other
coefficients are read from evaluations along that ray. Pointwise
convergence at three fixed radii is enough to recover all of them.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Free

open Filter Tier
open scoped Topology InnerProductSpace

namespace Multipole

variable {f g : Space → ℝ} {u : ℝ → Space → ℝ} {R : ℝ}

def Bounded (g : Space → ℝ) (R : ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ x, 0 < ‖x‖ → ‖x‖ < R → |g x| ≤ C

def Expansion (f g : Space → ℝ) (R : ℝ) : Prop :=
  ∃ (a : ℝ) (b c : Space → ℝ), ∀ y : Space, ‖y‖ = 1 → ∀ t : ℝ, 0 < t → t < R →
    t^3 * (f (t • y) - g (t • y)) = Poly a (b y) (c y) t

structure Representation (f g : Space → ℝ) (R : ℝ) (u : ℝ → Space → ℝ) : Prop where
  radius : 0 < R
  regular : Bounded g R
  source : Source u
  split : ∀ y, 0 < ‖y‖ → ‖y‖ < R →
    Tendsto (fun r => field (u r) y) (𝓝[>] 0) (𝓝 (f y - g y))

theorem Representation.ray (h : Representation f g R u) (y : Space) (hy : ‖y‖ = 1)
    (t : ℝ) (ht : 0 < t) (hR : t < R) :
    Tendsto (fun r => Poly (mono (u r)) (dip (u r) y) (quad (u r) y) t)
      (𝓝[>] 0) (𝓝 (t^3 * (f (t • y) - g (t • y)))) := by
  have he : ‖t • y‖ = t := by rw [norm_smul,hy,mul_one,Real.norm_eq_abs,abs_of_pos ht]
  have hn := ht.trans_eq he.symm
  have hu := h.source.jet_limit (norm_pos_iff.mp hn) (h.split _ hn (he.trans_lt hR))
  refine (hu.const_mul (t^3)).congr' ?_
  filter_upwards [h.source.cont,h.source.compact] with r hr hk
  exact integral_jet hr hk ht hy

theorem Representation.expand (h : Representation f g R u) : Expansion f g R := by
  obtain ⟨a,ha⟩ := (coefficient h.radius (h.ray (basis 0) (basis_unit 0))).1
  have he (y : Space) (hy : ‖y‖ = 1) : ∃ b c, ∀ t : ℝ, 0 < t → t < R →
      t^3 * (f (t • y) - g (t • y)) = Poly a b c t := by
    obtain ⟨a',b,c,ha',_,_,he⟩ := poly_limit h.radius (h.ray y hy)
    rw [tendsto_nhds_unique ha ha']
    exact ⟨b,c,he⟩
  choose! b c hbc using he
  exact ⟨a,b,c,hbc⟩

end Multipole

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Free
end
