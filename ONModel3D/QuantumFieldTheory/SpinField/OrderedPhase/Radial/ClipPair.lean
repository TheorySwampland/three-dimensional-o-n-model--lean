module

public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Radial.Order
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Radial.Monotone
import Mathlib.Tactic.Ring

/-! Clipped comparison across two consecutive bonds in continuity/small.md,
lines 87–96. The excess splits into an angular word and the same edge
with the remaining radial coefficient. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Radial

open MeasureTheory Critical.AxialComparison
open StatisticalMechanics.PhaseDiagram (spinProduct)
open scoped unitInterval

variable {N : ℕ+} {A : Finset (Fin N)} {i j : Fin N} {V E : Type} [Fintype V] [Fintype E]
  {D : Split A i j} {S : Graph V E} {ν : Measure (V → Spin N)}
  {w : (V → Spin N) → ℝ} {c ε : ℝ} {F G : (V → Coords) → ℝ}

/-- Use the finite spin product on the right of the density identity,
so no regularity of the original weight is required. -/
private theorem Density.integral_add_reading (h : Density D S ν w c)
    (hF : Continuous F) (hG : Continuous G) :
    (∫ η, w η * (F (D.coord ∘ η) + G (D.coord ∘ η)) ∂ν) =
      (∫ η, w η * F (D.coord ∘ η) ∂ν) + ∫ η, w η * G (D.coord ∘ η) ∂ν := by
  have hd : Continuous (fun η : V → Spin N => D.coord ∘ η) :=
    continuous_pi fun v => D.cont.comp (continuous_apply v)
  have hi {H : (V → Coords) → ℝ} (hH : Continuous H) :
      Integrable (fun η => H (D.coord ∘ η) * S.boltzmann (D.coord ∘ η)) (spinProduct N V) :=
    ((hH.mul S.continuous_boltzmann).comp hd).integrable_of_hasCompactSupport (.of_compactSpace _)
  rw [h.integral (fun z => F z + G z) (hF.add hG), h.integral _ hF, h.integral _ hG]
  simp only [add_mul, integral_add (hi hF) (hi hG), mul_add]

private theorem Density.positive_add_reading (h : Density D S ν w c) (a : V)
    (hF : Continuous F) (hG : Continuous G)
    (hf : Positive ν w (fun η => F (D.coord ∘ η)) (fun η => (η a).val i))
    (hg : Positive ν w (fun η => G (D.coord ∘ η)) (fun η => (η a).val i)) :
    Positive ν w (fun η => F (D.coord ∘ η) + G (D.coord ∘ η)) (fun η => (η a).val i) := by
  have he := h.integral_add_reading (hF.mul (continuous_spin a)) (hG.mul (continuous_spin a))
  simp only [Pi.mul_apply, Radial.spin, Function.comp_apply, D.fst] at he
  rw [Positive, h.integral_add_reading hF hG]
  simp only [add_mul]
  rw [he, mul_add]
  exact add_le_add hf hg

private theorem Density.positive_scaled_edge (h : Density D S ν w c)
    (u v l a : V) {g : ℝ → ℝ} (hg : Continuous g) (hn : ∀ r : V → I, 0 ≤ g (r v).val)
    (hm : Monotone (fun r : V → I => g (r v).val)) :
    Positive ν w (fun η => g (left v v (D.coord ∘ η)) * left u l (D.coord ∘ η))
      (fun η => (η a).val i) := by
  refine h.positive_word (t := fun r => g (r v).val * (radius r u * radius r l))
    ((hg.comp (continuous_left v v)).mul (continuous_left u l)) (.edge u l) ?_
    (fun r => mul_nonneg (hn r) (radius_pair_mem u l r).1)
    (fun r s hrs => mul_le_mul (hm hrs) (monotone_radius_pair u l hrs)
      (radius_pair_mem u l r).1 (hn s)) a
  intro r z b
  simp only [Pi.mul_apply, Function.comp_apply, left_diagonal, left_sample, mul_assoc]

theorem Density.clipped (h : Density D S ν w c) (u v l a : V) (hε : 0 < ε) :
    Positive ν w (fun η => min 1 (proj A (η v) (η v) / ε) * proj A (η u) (η l))
      (fun η => (η a).val i) := by
  simpa only [left, Function.comp_apply, D.left] using
    h.positive_scaled_edge u v l a (g := fun r => min 1 (r / ε))
      (continuous_const.min (continuous_id.div_const ε)) (clip_nonneg v hε) (monotone_clip v hε)

theorem Density.excess (h : Density D S ν w c) (u v l a : V) (hε : 0 < ε) :
    Positive ν w
      (fun η => 2 * (proj A (η u) (η v) * proj A (η v) (η l)) -
        ε * (min 1 (proj A (η v) (η v) / ε) * proj A (η u) (η l)))
      (fun η => (η a).val i) := by
  let H (s : V → Coords) := 2 * left u v s * left v l s - left v v s * left u l s
  let g (r : ℝ) := r - ε * min 1 (r / ε)
  have hH : Continuous H := (((continuous_left u v).const_mul 2).mul (continuous_left v l)).sub
    ((continuous_left v v).mul (continuous_left u l))
  have hg : Continuous g :=
    continuous_id.sub ((continuous_const.min (continuous_id.div_const ε)).const_mul ε)
  have h1 := h.positive_word (t := fun r => (r v).val * (radius r u * radius r l))
    hH (.triple u v l) (fun r z b => triple_sample D.P D.Q r z b u v l)
    (fun r => mul_nonneg (r v).property.1 (radius_pair_mem u l r).1)
    (fun r s hrs => mul_le_mul (hrs v) (monotone_radius_pair u l hrs)
      (radius_pair_mem u l r).1 (s v).property.1) a
  have h2 := h.positive_scaled_edge u v l a hg (remainder_nonneg v hε) (monotone_remainder v hε)
  have hs := h.positive_add_reading a hH
    ((hg.comp (continuous_left v v)).mul (continuous_left u l)) h1 h2
  convert hs using 1
  funext η
  simp only [H, g, Pi.mul_apply, left, Function.comp_apply, D.left]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Radial
end
