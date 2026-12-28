module

public import ONModel3D.StatisticalMechanics.Cylinder.Displacement.Flip

/-! The two sign projections commute with reflections on the other axis. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Displacement

open MeasureTheory Filter
open Stiffness
open Stiffness.Mark
open FixedCenter.Large.Wick (signed energy)
open LeeYang (mean prior partition)
open scoped InnerProductSpace

variable {V : Type} [Fintype V] [DecidableEq V] {N : ℕ+}
variable {J : V → V → ℝ} {H : V → SpinSpace N} {f ℓ q a : V → ℝ}
variable {u v : SpinSpace N} {E : Axes N}
variable {F G : (V → Spin N) → ℝ} {A B : Finset V} {C D : ℝ}

theorem blind_conditional (J : V → V → ℝ) (H : V → SpinSpace N)
    (hv : ‖v‖ = 1) (F : (V → Spin N) → ℝ) :
    blind v (conditional J H v F) := by
  intro s σ
  simp only [conditional,along_mirror hv,mirror_comp hv]
  exact sign_shift _ _ _ (fun z => F (mirror v z σ)) s

theorem conditional_other (J : V → V → ℝ) (H : V → SpinSpace N)
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (huv : ⟪u,v⟫_ℝ = 0) (hF : blind u F) :
    blind u (conditional J H v F) := by
  intro s σ
  unfold blind at hF
  simp only [conditional,along_other hu ((real_inner_comm _ _).trans huv),
    ← mirror_comm hu hv huv, hF]

theorem blind_posterior (J : V → V → ℝ) (H : V → SpinSpace N) (E : Axes N)
    (F : (V → Spin N) → ℝ) :
    blind E.p (posterior J H E F) ∧ blind E.q (posterior J H E F) :=
  ⟨blind_conditional _ _ E.norm_p _,conditional_other _ _ E.norm_q E.norm_p E.inner_qp
    (blind_conditional _ _ E.norm_q _)⟩

omit [Fintype V] [DecidableEq V] in
theorem reads_of_dependsOn (v : SpinSpace N) (hF : DependsOn F (A : Set V)) :
    reads v A F := by
  intro σ s z he
  apply hF
  intro i hi
  simp only [mirror,he i hi]

theorem reads_conditional (J : V → V → ℝ) (H : V → SpinSpace N)
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (huv : ⟪u,v⟫_ℝ = 0)
    (hF : reads u A F) : reads u A (conditional J H v F) := by
  intro σ s z he
  simp only [conditional,along_other hu ((real_inner_comm _ _).trans huv),
    ← mirror_comm hu hv huv]
  exact congrArg (fun P => signMean J (along v H) P (along v (vectors σ)))
    (funext fun t => hF (mirror v t σ) he)

theorem continuous_sign {X : Type} [TopologicalSpace X] {P : X → (V → ℤˣ) → ℝ}
    {b : X → V → ℝ} (hP : ∀ s, Continuous fun x => P x s) (hb : Continuous b) :
    Continuous fun x => signMean J ℓ (P x) (b x) := by
  unfold signMean
  refine Continuous.div₀ ?_ (continuous_mass.comp hb) (fun x => (mass_pos _).ne')
  unfold signSum
  refine Continuous.div_const (continuous_finsetSum _ fun s _ => (hP s).mul ?_) _
  unfold energy signed
  fun_prop

theorem continuous_conditional (v : SpinSpace N) (hF : Continuous F) :
    Continuous (conditional J H v F) :=
  continuous_sign (fun s => hF.comp (Axes.continuous_mirror v s))
    ((continuous_along v).comp continuous_vectors)

theorem continuous_posterior (E : Axes N) (hF : Continuous F) :
    Continuous (posterior J H E F) :=
  continuous_conditional _ (continuous_conditional _ hF)

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Displacement
end
