module

public import Hilbert6.Spectral.Unbounded.Basic
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Submodule

/-! The doubled graph for (9). In symmetric and antisymmetric coordinates
the two blocks are the closure of the given graph and its adjoint.
Taking the orthogonal complement twice implements graph closure. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Rotation

open WithLp Set
open scoped InnerProductSpace

abbrev Twin (H : Type*) := WithLp 2 (H × H)

namespace Double

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

def direct : Twin H × Twin H →ₗ[ℂ] Twin H where
  toFun p := toLp 2 (p.1.fst,p.2.snd)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def skew : Twin H × Twin H →ₗ[ℂ] Twin H where
  toFun p := toLp 2 (p.2.fst,-p.1.snd)
  map_add' p q := by
    change toLp 2 (_, -(p.1.snd + q.1.snd)) = toLp 2 (_, -p.1.snd + -q.1.snd)
    rw [neg_add]
    rfl
  map_smul' c p := by
    change toLp 2 (_, -(c • p.1.snd)) = toLp 2 (_, c • -p.1.snd)
    rw [smul_neg]
    rfl

def graph (G : Submodule ℂ (Twin H)) : Submodule ℂ (Twin H × Twin H) :=
  Gᗮᗮ.comap direct ⊓ Gᗮ.comap skew

theorem graph_mem {G : Submodule ℂ (Twin H)} (p : Twin H × Twin H) :
    p ∈ graph G ↔ direct p ∈ Gᗮᗮ ∧ skew p ∈ Gᗮ := Iff.rfl

theorem pairing (x y a b : Twin H) :
    ⟪b,x⟫_ℂ - ⟪a,y⟫_ℂ =
      ⟪skew (a,b),direct (x,y)⟫_ℂ - ⟪direct (a,b),skew (x,y)⟫_ℂ := by
  change _ = ⟪toLp 2 (b.fst,-a.snd),toLp 2 (x.fst,y.snd)⟫_ℂ -
    ⟪toLp 2 (a.fst,b.snd),toLp 2 (y.fst,-x.snd)⟫_ℂ
  simp only [prod_inner_apply,ofLp_fst,ofLp_snd,inner_neg_left,inner_neg_right]
  abel

theorem adjoint_graph (G : Submodule ℂ (Twin H)) : (graph G).adjoint = graph G := by
  ext ⟨x,y⟩
  rw [Submodule.mem_adjoint_iff,graph_mem]
  constructor
  · intro h
    constructor
    · rw [Submodule.mem_orthogonal]
      intro z hz
      have hp : (toLp 2 (0,-z.snd),toLp 2 (z.fst,0)) ∈ graph G := by
        rw [graph_mem]
        refine ⟨Gᗮᗮ.zero_mem,?_⟩
        change toLp 2 (z.fst,- -z.snd) ∈ Gᗮ
        rw [neg_neg]
        exact hz
      have he := h _ _ hp
      rw [pairing] at he
      change ⟪toLp 2 (z.fst,- -z.snd),direct (x,y)⟫_ℂ -
        ⟪(0 : Twin H),skew (x,y)⟫_ℂ = 0 at he
      rw [neg_neg,inner_zero_left,sub_zero] at he
      exact he
    · rw [Submodule.mem_orthogonal]
      intro z hz
      have hp : (toLp 2 (z.fst,0),toLp 2 (0,z.snd)) ∈ graph G := by
        rw [graph_mem]
        refine ⟨G.le_orthogonal_orthogonal hz,?_⟩
        change toLp 2 ((0:H),-(0:H)) ∈ Gᗮ
        rw [neg_zero]
        exact Gᗮ.zero_mem
      have he := h _ _ hp
      rw [pairing] at he
      change ⟪toLp 2 ((0:H),-(0:H)),direct (x,y)⟫_ℂ - ⟪z,skew (x,y)⟫_ℂ = 0 at he
      rw [neg_zero] at he
      change ⟪(0 : Twin H),direct (x,y)⟫_ℂ - ⟪z,skew (x,y)⟫_ℂ = 0 at he
      simpa only [inner_zero_left,zero_sub,neg_eq_zero] using he
  · rintro ⟨hx,hy⟩ a b hab
    obtain ⟨ha,hb⟩ := (graph_mem _).mp hab
    rw [pairing,(Gᗮ.mem_orthogonal _).mp hx _ hb,(Gᗮ.mem_orthogonal' _).mp ha _ hy,sub_self]

end Double

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Rotation
end
