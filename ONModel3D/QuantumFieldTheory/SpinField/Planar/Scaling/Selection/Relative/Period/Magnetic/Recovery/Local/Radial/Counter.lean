module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Local.Radial.Extraction
public import Mathlib.LinearAlgebra.Dual.Lemmas


/-! Finite counterterms preserve representability of convergent
observations. Only the functionals vanishing on all counterterms
need a representative of the unsubtracted sum. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Local.Radial

open Filter Set Finset
open scoped Topology NNReal ENNReal

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℕ → ℝ} {s : ℝ} {D : ℝ → ℝ} {Y : ℝ → E}


open Module Submodule

variable (H : Submodule ℝ (E →L[ℝ] ℝ)) (x : ℕ → E)

def convergent : Submodule ℝ (E →L[ℝ] ℝ) where
  carrier := {L | L ∈ H ∧ ∃ b, Tendsto (fun n => L (x n)) atTop (𝓝 b)}
  zero_mem' := ⟨H.zero_mem,0,tendsto_const_nhds⟩
  add_mem' := by
    rintro L M ⟨hL,c,hc⟩ ⟨hM,d,hd⟩
    exact ⟨H.add_mem hL hM,c+d,hc.add hd⟩
  smul_mem' := by
    rintro t L ⟨hL,c,hc⟩
    exact ⟨H.smul_mem t hL,t*c,hc.const_mul t⟩

def value (L : convergent H x) := L.property.2.choose

theorem approaches (L : convergent H x) :
    Tendsto (fun n => L.val (x n)) atTop (𝓝 (value H x L)) := L.property.2.choose_spec

def functional : Dual ℝ (convergent H x) where
  toFun := value H x
  map_add' L M := tendsto_nhds_unique (approaches H x (L+M))
    ((approaches H x L).add (approaches H x M))
  map_smul' c L := tendsto_nhds_unique (approaches H x (c • L)) ((approaches H x L).const_mul c)

def sample (v : E) : Dual ℝ (convergent H x) where
  toFun L := L.val v
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def represents (H : Submodule ℝ (E →L[ℝ] ℝ)) (x : ℕ → E) (v : E) : Prop :=
  ∀ L ∈ H, ∀ b, Tendsto (fun n => L (x n)) atTop (𝓝 b) → L v = b

theorem counter {ι : Type} [Fintype ι] (z : ℕ → E) (q : ι → E)
    (hq : ∀ n, x n - z n ∈ span ℝ (Set.range q)) (v : E)
    (hv : represents H x v) : ∃ w, represents H z w := by
  let F := functional H z - sample H z v
  let T := fun i => sample H z (q i)
  have he : ⨅ i, LinearMap.ker (T i) ≤ LinearMap.ker F := by
    intro L hL
    have hz : ∀ i, L.val (q i) = 0 := fun i => (Submodule.mem_iInf _).mp hL i
    have hh : span ℝ (Set.range q) ≤ LinearMap.ker L.val.toLinearMap := by
      refine span_le.mpr ?_
      rintro _ ⟨i,rfl⟩
      exact hz i
    have hm := (approaches H z L).congr fun n =>
      (sub_eq_zero.mp ((map_sub L.val _ _).symm.trans (hh (hq n)))).symm
    exact sub_eq_zero.mpr (hv _ L.property.1 _ hm).symm
  have hh : F ∈ span ℝ (Set.range T) := by
    apply mem_span_of_iInf_ker_le_ker (E := ↥(convergent H z)) (L := T) (K := F)
    exact he
  obtain ⟨c,hc⟩ := (mem_span_range_iff_exists_fun ℝ).mp hh
  refine ⟨v + ∑ i, c i • q i,fun L hL b hb => ?_⟩
  let l : convergent H z := ⟨L,hL,b,hb⟩
  have ht := LinearMap.congr_fun hc l
  rw [LinearMap.sum_apply] at ht
  have hp : functional H z l = b := tendsto_nhds_unique (approaches H z l) hb
  change (∑ i, c i • L (q i)) = functional H z l - L v at ht
  rw [map_add,map_sum]
  simp only [map_smul,ht,hp,add_sub_cancel]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Local.Radial
end
