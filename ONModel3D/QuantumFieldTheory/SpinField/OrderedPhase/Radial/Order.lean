module

public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Radial.Conditional
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Radial.Integration
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Radial.Word

/-! Pass a conditional angular comparison to the full finite measure using the
amplitude lattice inequality, embedding/association/longitudinal.md, lines 33–38. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase

open Filter MeasureTheory
open scoped Topology InnerProductSpace
open QFTModel.ONModel3D.StatisticalMechanics
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram

namespace Radial

open Critical.AxialComparison
open scoped unitInterval

variable {N : ℕ+} {i j : Fin N} {A : Finset (Fin N)} {V E : Type}
variable [Fintype V] [Fintype E] {D : Split A i j} {S : Graph V E}
    {ν : Measure (V → Spin N)} {w : (V → Spin N) → ℝ} {c : ℝ}

theorem Graph.monotone_spin (S : Graph V E) (P Q : Sector) (x : V) :
    Monotone (S.conditional P Q (spin x)) := by
  have h := P.good S.x S.y S.hJ S.hh
  intro u v huv
  rw [S.conditional_spin, S.conditional_spin]
  exact mul_le_mul (radius_mono huv x) (h.mono (.face x) huv)
    (h.mem (.face x) u).1 (radius_nonneg _ _)

variable {H : (V → Coords) → ℝ} {r t : (V → I) → ℝ}

theorem Density.positive_left (h : Density D S ν w c)
    (hH : Continuous H) {F : (V → D.P.Ω) → ℝ} (hF : Word D.P.dir F)
    (hval : ∀ u a b, H (sample D.P D.Q u a b) = r u + t u * F a)
    (ht : ∀ u, 0 ≤ t u)
    (hm : Monotone (fun u => r u + t u * average D.P.μ D.P.dir S.x S.y S.J S.h F u))
    (x : V) :
    Positive ν w (fun η => H (D.coord ∘ η)) (fun η => (η x).val i) := by
  have hu (η : V → Spin N) : spin x (D.coord ∘ η) = (η x).val i := D.fst _
  simp_rw [← hu]
  refine h.positive hH (continuous_spin x) ?_ (S.monotone_spin _ _ x) fun u =>
    S.conditional_left_mul _ _ u hF (hval u) (ht u) x
  simpa only [show S.conditional D.P D.Q H =
    fun u => r u + t u * average D.P.μ D.P.dir S.x S.y S.J S.h F u from
      funext fun u => S.conditional_left _ _ u hF (hval u)] using hm

theorem Density.positive_right (h : Density D S ν w c)
    (hH : Continuous H) {F : (V → D.Q.Ω) → ℝ} (hF : Word D.Q.dir F)
    (hval : ∀ u a b, H (sample D.P D.Q u a b) = r u + t u * F b)
    (hm : Monotone (fun u => r u + t u * average D.Q.μ D.Q.dir S.x S.y S.K S.g F (otherBlock u)))
    (x : V) :
    Positive ν w (fun η => H (D.coord ∘ η)) (fun η => (η x).val i) := by
  have hu (η : V → Spin N) : spin x (D.coord ∘ η) = (η x).val i := D.fst _
  simp_rw [← hu]
  refine h.positive hH (continuous_spin x) ?_ (S.monotone_spin _ _ x) fun u =>
    (S.conditional_right_mul _ _ u hF (hval u) x).le
  simpa only [show S.conditional D.P D.Q H =
    fun u => r u + t u * average D.Q.μ D.Q.dir S.x S.y S.K S.g F (otherBlock u) from
      funext fun u => S.conditional_right _ _ u hF (hval u)] using hm

theorem Density.positive_word (h : Density D S ν w c)
    (hH : Continuous H) {F : (V → D.P.Ω) → ℝ} (hF : Word D.P.dir F)
    (hval : ∀ u a b, H (sample D.P D.Q u a b) = t u * F a)
    (ht : ∀ u, 0 ≤ t u) (hm : Monotone t) (x : V) :
    Positive ν w (fun η => H (D.coord ∘ η)) (fun η => (η x).val i) := by
  have hp := D.P.good S.x S.y S.hJ S.hh
  refine h.positive_left (r := fun _ => 0) hH hF
    (fun u a b => by rw [zero_add, hval]) ht ?_ x
  exact fun u v huv => add_le_add le_rfl
    (mul_le_mul (hm huv) (hp.mono hF huv) (hp.mem hF u).1 (ht v))

theorem Density.spin (h : Density D S ν w c) (x y : V) :
    Positive ν w (fun η => (η x).val i) (fun η => (η y).val i) := by
  have ha := h.positive_word (t := fun u => radius u x) (continuous_spin x) (.face x)
    (fun u a b => spin_sample _ _ u a b x) (fun u => radius_nonneg u x)
    (fun _ _ huv => radius_mono huv x) y
  simpa only [Radial.spin, Function.comp_apply, D.fst] using ha

theorem Density.edge (h : Density D S ν w c) (x y z : V) :
    Positive ν w (fun η => proj A (η x) (η y)) (fun η => (η z).val i) := by
  have ha := h.positive_word (t := fun u => radius u x * radius u y)
    (continuous_left x y) (.edge x y) (fun u a b => left_sample _ _ u a b x y)
    (fun u => (radius_pair_mem x y u).1) (monotone_radius_pair x y) z
  simpa only [left, Function.comp_apply, D.left] using ha

end Radial

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase
end
