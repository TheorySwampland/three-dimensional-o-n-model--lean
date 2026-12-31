module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Boost.Source.Approximate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Boost.Source.Cauchy
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Perturb.Cross
import UniqueCFT.Conformal.Modular.Tomita

/-! Moving the final slot of an ordered product to the
commutant at half a turn commutes with strong approximation. -/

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

open UniqueCFT.Entropy.PulseWord.Algebra (Conjugation)
variable {ι : Type} {A : H →L[ℂ] H} {Y : ℕ → ℂ → H →L[ℂ] H}
    {V : ι → ℂ → H →L[ℂ] H} {l : List (ℝ × ι)}

theorem append_last (hv : ∀ i, Orbit h h' (V i)) {i : ι} (hi : IsSelfAdjoint (V i 0)) :
    orbitWord V Ω (l ++ [(π,i)]) = (J₀).push (V i 0) (orbitWord V Ω l) := by
  have hm : (J₀).push (V i 0) ∈ M.commutant := by
    rw [← conjugation_image h h']
    exact Conjugation.push_mem_image _ ((hv i).mem 0)
  have hc := DFunLike.congr_fun (VonNeumannAlgebra.mem_commutant_iff.mp hm _
    ((orbitProduct_orbit hv l).mem 0)) Ω
  simp only [orbitWord,orbitProduct,List.map_append,List.prod_append,List.map_singleton,
    List.prod_singleton,zero_add,mul_apply_eq_comp,half_push (hv i),hi.star_eq]
  simpa only [orbitProduct,zero_add,mul_apply_eq_comp] using hc

theorem push_limit (hY : Smooth h h' A a Y) {X : ℕ → H} {x : H} (hx : Tendsto X atTop (𝓝 x)) :
    Tendsto (fun k => (J₀).push (Y k 0) (X k)) atTop (𝓝 ((J₀).push A x)) := by
  refine compose_limit (fun k => ((J₀).push_norm_le _).trans (hY.bound k)) hx ?_
  exact ((J₀).act.continuous.tendsto _).comp (hY.strong ((J₀).act x))

theorem mixed_limit (hY : Smooth h h' A a Y)
    {V : ℕ → ℕ → ℂ → H →L[ℂ] H} (hV : ∀ k i, Orbit h h' (V k i))
    {x : H} (hd : n*δ = π)
    (hv : Tendsto (fun k => orbitWord (V k) Ω (trail δ n)) atTop (𝓝 x)) :
    Tendsto (fun k => orbitWord (extend (Y k) (V k)) Ω (run δ n))
      atTop (𝓝 ((J₀).push A x)) := by
  refine (push_limit hY hv).congr fun k => ?_
  rw [run,hd,append_last (i := none) (extend_orbit (hY.orbit k) (hV k)) (hY.self k)]
  unfold orbitWord
  rw [tag_product]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Boost.Source
end
