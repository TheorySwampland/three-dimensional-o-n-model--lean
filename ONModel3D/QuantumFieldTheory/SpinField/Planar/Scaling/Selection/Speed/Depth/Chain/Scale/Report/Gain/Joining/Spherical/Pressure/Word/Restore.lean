module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Word.Read

/-! A product with distinct support labels recovers its support family and the vector carried on each support. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Word


open Finset MvPolynomial
open scoped Classical

variable {I : Type} {G : I → Type} [∀ i, Zero (G i)]
    {E : Type} [AddCommMonoid E] [Module ℂ E]

def domain (w : Multiset (Σ i, G i)) : Finset I := (w.map Sigma.fst).toFinset

def lookup (w : Multiset (Σ i, G i)) (i : I) : G i :=
  if h : ∃ x, Sigma.mk i x ∈ w then h.choose else 0

omit [∀ i, Zero (G i)] in
theorem domain_map (s : Finset I) (v : ∀ i, G i) :
    domain (s.val.map (fun i => Sigma.mk i (v i))) = s := by
  ext i
  simp [domain,Multiset.map_map]

theorem lookup_map (s : Finset I) (v : ∀ i, G i) {i : I} (hi : i ∈ s) :
    lookup (s.val.map (fun i => Sigma.mk i (v i))) i = v i := by
  let w := s.val.map (fun i => Sigma.mk i (v i))
  have he : ∃ x, Sigma.mk i x ∈ w := ⟨v i,Multiset.mem_map.mpr ⟨i,hi,rfl⟩⟩
  rw [lookup,dite_eq_left he]
  obtain ⟨j,_,hj⟩ := Multiset.mem_map.mp he.choose_spec
  have hji := congrArg Sigma.fst hj
  change j = i at hji
  subst j
  exact (eq_of_heq (Sigma.mk.inj hj).2).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Word
end
