module

public import ONModel3D.StatisticalMechanics.Susceptibility.Mark.Rotor
import all ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Radial.Conditional

/-! Conditional independence of the angular factors and association of the radial
marginal compare the mixed reading to the product of its means. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Mark

open LeeYang
open QuantumFieldTheory.SpinField.OrderedPhase
open QuantumFieldTheory.SpinField.OrderedPhase.Radial
open QuantumFieldTheory.SpinField.Critical.AxialComparison
open Stiffness.Slab (act continuous_act graph density_act)
open scoped unitInterval

variable {N : ℕ+} {V E : Type} [Fintype V] [Fintype E] {i k : Fin N}
  {u v : E → V} {J : E → ℝ} {f : V → ℝ}

/-- At fixed radii, a product of readings on the two blocks factorizes. -/
theorem blocks (S : Radial.Graph V E) (P Q : Sector) (t : V → I)
    {F G : (V → Coords) → ℝ} {A : (V → P.Ω) → ℝ} {B : (V → Q.Ω) → ℝ}
    (hF : ∀ z w, F (sample P Q t z w) = A z) (hG : ∀ z w, G (sample P Q t z w) = B w) :
    S.conditional P Q F t * S.conditional P Q G t = S.conditional P Q (F * G) t := by
  have h1 := S.conditional_first P Q t hF
  have h2 : S.conditional P Q G t =
      average Q.μ Q.dir S.x S.y S.K S.g B (otherBlock t) := by
    simp only [Radial.Graph.conditional, hG, Radial.Graph.average_const P S.x S.y S.hJ S.hh]
  rw [h1, h2, mul_comm, Radial.Graph.conditional]
  simp only [Pi.mul_apply, hF, hG, Radial.Graph.average_scale Q S.x S.y]
  simp only [mul_comm (A _), Radial.Graph.average_scale P S.x S.y]

theorem blocks_same (S : Radial.Graph V E) (Q : Sector) (a b x y : V) (t : V → I) :
    S.conditional rotors Q (same a b) t * S.conditional rotors Q (fun z => -right x y z) t =
      S.conditional rotors Q (same a b * (fun z => -right x y z)) t :=
  blocks S rotors Q t (fun z w => same_sample Q t z w a b)
    (fun z w => congrArg Neg.neg (right_sample rotors Q t z w x y))

/-- A same-sign pair in the first block against the full dot product in the complement. -/
theorem complement (h3 : 3 ≤ N.val) (h4 : N.val ≤ 4) (hik : i ≠ k) (hJ : ∀ e, 0 ≤ J e)
    (hf : 0 ≤ f) (a b x y : V) :
    let H := act i u v J f
    let F (η : V → Spin N) := (η a).val i * (η b).val i - (η a).val k * (η b).val k
    let G (η : V → Spin N) := proj ({i,k} : Finset (Fin N))ᶜ (η x) (η y)
    mean H (fun η => F η * G η) ≤ mean H F * mean H G := by
  intro H F G
  obtain ⟨j,D,hD,hd⟩ := rotor_split h3 h4 hik
  let S := graph u v hJ hf
  have hp := (density_act D (h := f) hJ hf).positive (continuous_same a b)
    (continuous_right x y).neg (by rw [hD]; exact monotone_same S D.Q a b)
    (monotone_right S D.Q D.P x y) (by rw [hD]; exact fun t => (blocks_same S D.Q a b x y t).le)
  have he (η : V → Spin N) : same a b (D.coord ∘ η) = F η := by
    simp only [same, Function.comp_apply, hd, F]
  have hg (η : V → Spin N) : right x y (D.coord ∘ η) = G η := D.right _ _
  have hc := Stiffness.Slab.covariance_nonneg (continuous_act i u v J f) hp
  simp only [he, hg, Pi.neg_apply, covariance, mul_neg, LayerBridge.Capacity.mean_neg] at hc
  dsimp only [H]
  linarith only [hc]

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Mark
end
