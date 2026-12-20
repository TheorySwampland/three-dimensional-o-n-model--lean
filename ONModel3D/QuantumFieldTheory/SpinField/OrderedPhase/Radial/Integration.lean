module

public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Radial.Average

/-! Conditional expectations on the two angular factors, with the radial
marginal from embedding/association/rank.md, lines 96–100. -/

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

theorem continuous_proj (A : Finset (Fin N)) :
    Continuous fun s : Spin N × Spin N => proj A s.1 s.2 :=
  continuous_finsetSum _ fun a _ =>
    (((EuclideanSpace.proj a).continuous.comp continuous_subtypeVal).comp continuous_fst).mul
      (((EuclideanSpace.proj a).continuous.comp continuous_subtypeVal).comp continuous_snd)

theorem continuous_diagonal (A : Finset (Fin N)) :
    Continuous fun s : Spin N => proj A s s :=
  (continuous_proj A).comp (continuous_id.prodMk continuous_id)

variable [Fintype V] [Fintype E] {D : Split A i j} {S : Graph V E}
    {ν : Measure (V → Spin N)} {w : (V → Spin N) → ℝ} {c : ℝ}

theorem Density.integral_conditional (h : Density D S ν w c)
    {H : (V → Coords) → ℝ} (hH : Continuous H) :
    (∫ η, w η * H (D.coord ∘ η) ∂ν) = ∫ u, S.conditional D.P D.Q H u *
      (c * S.mass D.P D.Q u) ∂Measure.pi fun _ => D.prior := by
  rw [h.integral H hH, D.integral (F := fun z => H z * S.boltzmann z)
    (hH.mul S.continuous_boltzmann), ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with u
  rw [mul_left_comm, Graph.conditional_mul_mass]

theorem Density.integral_one (h : Density D S ν w c) :
    (∫ η, w η ∂ν) = ∫ u, c * S.mass D.P D.Q u ∂Measure.pi fun _ => D.prior := by
  simpa only [mul_one, Graph.conditional_const, one_mul] using
    h.integral_conditional (continuous_const (y := (1:ℝ)))

theorem Density.positive (h : Density D S ν w c)
    {F G : (V → Coords) → ℝ} (hF : Continuous F) (hG : Continuous G)
    (hf : Monotone (S.conditional D.P D.Q F)) (hg : Monotone (S.conditional D.P D.Q G))
    (hfg : ∀ u, S.conditional D.P D.Q F u * S.conditional D.P D.Q G u ≤
      S.conditional D.P D.Q (F * G) u) :
    Positive ν w (fun η => F (D.coord ∘ η)) (fun η => G (D.coord ∘ η)) :=
  positive_of_mixture D.prior (S.scale_partition D.P D.Q h.pos)
    (S.continuous_conditional _ _ hF) (S.continuous_conditional _ _ hG)
    (S.continuous_conditional _ _ (hF.mul hG)) hf hg hfg h.integral_one
    (h.integral_conditional hF) (h.integral_conditional hG) (h.integral_conditional (hF.mul hG))

theorem Density.associated (h : Density D S ν 1 c) : Associated ν (fun s => proj A s s) := by
  apply Associated.of_marginal D.prior (S.scale_partition D.P D.Q h.pos)
  intro H hH
  let F (z : V → Coords) := H (fun v => left v v z)
  have hf : Continuous F := hH.comp (continuous_pi fun v => continuous_left v v)
  have he (η : V → Spin N) : (1 : (V → Spin N) → ℝ) η * F (D.coord ∘ η) =
      H (fun v => proj A (η v) (η v)) := by
    simp only [F, left, Function.comp_apply, D.left, Pi.one_apply, one_mul]
  simp_rw [← he]
  rw [h.integral_conditional hf]
  apply integral_congr_ae
  filter_upwards with u
  have hx (a : V → D.P.Ω) (b : V → D.Q.Ω) :
      F (sample D.P D.Q u a b) = H (fun v => (u v).val) := by
    simp only [F, left_diagonal]
  have hu : S.conditional D.P D.Q F u = H (fun v => (u v).val) := by
    conv_rhs => rw [← S.conditional_const D.P D.Q u (H (fun v => (u v).val))]
    simp only [Graph.conditional, hx]
  rw [hu]

end Radial

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase
end
