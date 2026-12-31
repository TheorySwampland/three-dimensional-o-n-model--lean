module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Pole.Component
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Pole.Identify
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Pole.Direct

/-! Finite vector readings preserve critical components. The normalizing projection recovers the inverse period from one full stride of the direct sequence. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Pole

open Network.Flow (Channel)
open Filter Finset
open scoped Topology Ring InnerProductSpace


open Matrix Module
open Network.Flow.Mark (Chain)
open scoped Classical

variable {ι σ τ κ J X : Type} [CommRing J] [Algebra ℝ J] {p : ℕ}

theorem Component.critical {x c : ℕ → ι → J} (h : Component p x c) :
    Critical p x c := by
  refine ⟨h.finite,fun i μ => ?_⟩
  exact h.rest (μ.comp (LinearMap.proj i))

variable [Fintype ι]

theorem component_pi {x c : ℕ → ι → J}
    (h : ∀ i, Component p (fun n => x n i) (fun n => c n i)) : Component p x c := by
  let E (i : ι) : J →ₗ[ℝ] (ι → J) := LinearMap.pi fun j => if j = i then LinearMap.id else 0
  have he (y : ℕ → ι → J) : (fun n => ∑ i, E i (y n i)) = y := by
    funext n i
    rw [Finset.sum_apply,Finset.sum_eq_single_of_mem i (mem_univ i)]
    · simp [E]
    intro j _ hj
    simp [E,Ne.symm hj]
  have hc := component_sum (s := univ) (x := fun i n => E i (x n i))
    (c := fun i n => E i (c n i)) (fun i _ => (h i).map (E i))
  rwa [he,he] at hc

variable [Fintype τ] [DecidableEq τ] [Fintype κ]
    [AddCommGroup X] [Module J X] [FiniteDimensional ℝ J]
    {a : Chain κ J X} {S : Matrix κ ι J} {P : Matrix ι κ J} {c : κ → J}
    {Q : Matrix τ ι J} {U : Matrix ι τ J} {A T : Matrix τ τ J} {ρ : J →ₐ[ℝ] ℝ}
    {z : ℕ → ι → J}

structure Capture (a : Chain κ J X) (S : Matrix κ ι J) (P : Matrix ι κ J)
    (p : ℕ) (c : κ → J) (z : ℕ → ι → J) : Prop where
  symmetry : ∀ n, S *ᵥ P *ᵥ a.row (a.F c) n = a.row (a.F c) n
  critical : Critical p (direct a (row a P) (a.F c)) z

variable (h : Capture a S P p c z)
    (g : Regular ρ p Q (step a (row a P) S) U A T)
include h g

theorem Capture.power (n : ℕ) : Q *ᵥ z n = T^n *ᵥ Q *ᵥ z 0 := by
  have he := g.fixed (direct_solves a (row a P) S P c h.symmetry) h.critical
  have hz := congrFun he n
  rw [hz,forward,Matrix.mulVec_mulVec,g.projected,one_mulVec]

theorem Capture.observe {O : X →ₗ[J] σ → J} {Y : Matrix σ τ J} {d : ℕ → σ → J}
    (hd : Critical p (direct a O (a.F c)) d)
    (hU : Decays (step a O S)) (hY : Resolves (step a O S) U A Y) :
    d 0 = Y *ᵥ Q *ᵥ z 0 := by
  have he := g.external (direct_solves a (row a P) S P c h.symmetry)
    h.critical hd hU hY (direct_solves a O S P c h.symmetry)
  rw [he,forward,pow_zero,one_mulVec]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Pole
end
