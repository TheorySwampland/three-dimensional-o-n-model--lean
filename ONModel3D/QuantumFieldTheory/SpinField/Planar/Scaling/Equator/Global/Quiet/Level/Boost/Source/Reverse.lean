module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Boost.Source.Terminal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Boost.Source.Value
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Perturb.Cross
import Mathlib.Tactic.Ring

/-! Modular reflection reverses the angular word and replaces
each angle by its complement. This reversal also interchanges
the open and closed ends of the uniform subdivision. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Boost.Source

open Filter Set Real Perturb
open UniqueCFT.Modular
open scoped Topology InnerProductSpace ComplexConjugate

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : VonNeumannAlgebra H} {Ω : H} {h : Cyclic M Ω} {h' : Cyclic M.commutant Ω}
    {α β δ a b : ℝ} {n i : ℕ}

local notation "S₀" => standard h h'
local notation "J₀" => modularConjugation S₀
local notation "U₀" => (fun t => LinearIsometryEquiv.toLinearIsometry (unitary S₀ t))

open Critical MeasureTheory
open Recovery.Plane (space project vacuum)
variable {Q : FieldLaw 2} {j : space Q →ₗᵢ[ℂ] H}
    {ht : ∀ θ, MeasurePreserving (tiltField θ) Q.toMeasure Q.toMeasure}
    {X : ℕ → Field 2 → ℝ} (hX : ∀ i, TraceAction M j b (X i))
    (hj : j (vacuum Q) = Ω) (ha : AngleReach j (standard h h') ht)
    {V : ℕ → ℕ → ℂ → H →L[ℂ] H} (hV : ∀ i, Smooth h h' (hX i).op b (fun k => V k i))

open UniqueCFT.Entropy.PulseWord.Algebra (Conjugation)

theorem reverse_product {A : ℕ → ℂ → H →L[ℂ] H}
    (ha : ∀ i z, star (A i (conj z)) = A i z) (l : List (ℝ × ℕ)) :
    orbitProduct A (reverseAt π l) 0 = star (orbitProduct A l (conj (π * Complex.I))) := by
  induction l with
  | nil => simp [orbitProduct,reverseAt]
  | cons p l ih =>
    have hp : A p.2 (0 + (π-p.1:ℝ) * Complex.I) =
        star (A p.2 (conj (π * Complex.I) + p.1 * Complex.I)) := by
      rw [← ha p.2 (0 + (π-p.1:ℝ) * Complex.I)]
      congr 2
      simp only [zero_add,map_mul,map_sub,Complex.ofReal_sub,Complex.conj_ofReal,Complex.conj_I]
      ring
    rw [show reverseAt π (p :: l) = reverseAt π l ++ [(π-p.1,p.2)] by
      simp [reverseAt]]
    unfold orbitProduct at ih ⊢
    rw [List.map_append,List.prod_append,List.map_singleton,List.prod_singleton,List.map_cons,
      List.prod_cons,star_mul,ih,hp]

theorem reverse_word {A : ℕ → ℂ → H →L[ℂ] H} (ho : ∀ i, Orbit h h' (A i))
    (hs : ∀ i, IsSelfAdjoint (A i 0)) (l : List (ℝ × ℕ)) :
    orbitWord A Ω (reverseAt π l) = (J₀).act (orbitWord A Ω l) := by
  have he := half_push (orbitProduct_orbit ho l).adjoint
  simp only [map_zero,star_star,Conjugation.push_apply,modularConjugation_vacuum h h'] at he
  rw [orbitWord,reverse_product (fun i => (ho i).self_of_zero (hs i))]
  exact he

include hj ha hV

theorem reverse_trace (hd : 0 < δ) (hn : n*δ = π) :
    traceWord (c := fun _ => b) hX (trail δ n) =
      (J₀).act (traceWord (c := fun _ => b) hX (start δ n)) := by
  have hl := interior_limit hX hj ha hV (start_ordered hd hn.le)
    (fun p hp => (start_range hd hp).2.trans_eq hn)
  refine tendsto_nhds_unique (terminal hX hj ha hV hd hn) ((((J₀).act.continuous.tendsto _).comp hl).congr
    fun k => ?_)
  dsimp only [Function.comp_apply]
  rw [← reverse_word (fun i => (hV i).orbit k) (fun i => (hV i).self k),← hn,reverse_start]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Boost.Source
end
