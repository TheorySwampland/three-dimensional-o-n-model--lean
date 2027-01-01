module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Local.Radial.Weight
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Scalar
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Measure


/-! Borel tests determine a linear form on all coefficients of
a normal graph. Pulling back through a weighted step preserves them. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Local.Radial

open UniqueCFT.Rigidity.Arc (Jet)
open Power (diagonal shift pure)
open Module Finset
open scoped Classical

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {n : ℕ} {q : Jet ℂ n} {t : ℝ}


open Network
variable {Ω : Type} [MeasurableSpace Ω]

local notation "J" => Jet ℂ n
local notation "Y" => Values n (N Ω)

theorem split (x : Values n X) :
    (∑ i, pure (basis n i) (x i)) = x := by
  funext k
  simp only [Finset.sum_apply,Power.pure,component,Basis.coord_apply,Basis.repr_self,
    Finsupp.single_apply,ite_smul,one_smul,zero_smul,Finset.sum_ite_eq',mem_univ,ite_true]

def tests (Ω : Type) [MeasurableSpace Ω] (n : ℕ) :
    Submodule ℝ (Values n (N Ω) →L[ℝ] ℝ) where
  carrier := {L | ∀ b : Jet ℂ n, ∃ f, ∀ x : N Ω, L (pure b x) = N.eval Ω x f}
  zero_mem' := fun _ => ⟨0,fun _ => (map_zero _).symm⟩
  add_mem' := by
    intro L M hL hM b
    obtain ⟨f,hf⟩ := hL b
    obtain ⟨g,hg⟩ := hM b
    exact ⟨f+g,fun x => by rw [_root_.add_apply,hf,hg,map_add]⟩
  smul_mem' := by
    intro a L hL b
    obtain ⟨f,hf⟩ := hL b
    exact ⟨a • f,fun x => by rw [_root_.smul_apply,hf,map_smul]⟩

def atom (w : Ω → ℝ) (q : Jet ℂ n × Ω) : Y :=
  pure q.1 (w q.2 • N.dirac q.2)

theorem separates {w : Ω → ℝ} (hw : ∀ x, w x ≠ 0) (L : Y →L[ℝ] ℝ)
    (hL : L ∈ tests Ω n) (h : ∀ i, L (atom w i) = 0) : L = 0 := by
  refine ContinuousLinearMap.ext fun x => ?_
  rw [← split x,map_sum]
  refine sum_eq_zero fun i _ => ?_
  obtain ⟨f,hf⟩ := hL (basis n i)
  have he : f = 0 := by
    refine Table.ext fun y => ?_
    have hh := h (basis n i,y)
    rw [atom,hf,map_smul,_root_.smul_apply,smul_eq_mul,N.eval_dirac] at hh
    exact (mul_eq_zero.mp hh).resolve_left (hw y)
  rw [hf,he,map_zero]

theorem test_graded (U : N Ω →L[ℝ] N Ω)
    (hu : ∀ t, ∃ r, ∀ x, N.eval _ (U x) t = N.eval _ x r)
    (q : J) (j : ℕ) (L : Y →L[ℝ] ℝ) (hL : L ∈ tests Ω n) :
    L.comp (graded q j U) ∈ tests Ω n := by
  intro b
  obtain ⟨f,hf⟩ := hL (q^j*b)
  obtain ⟨g,hg⟩ := hu f
  exact ⟨g,fun x => by rw [ContinuousLinearMap.comp_apply,graded_pure,hf,hg]⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Local.Radial
end
