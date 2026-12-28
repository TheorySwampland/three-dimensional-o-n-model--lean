module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Letter.Unit.Squeeze
import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.SelectionSpace

/-! On a reciprocal mesh a weak probe limit pins down the
change of field unit. Any subsequential limit of the multiplier
must satisfy the same smooth normalization identities. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Letter.Unit

open MeasureTheory Filter Critical NonGaussian Scaling
open scoped Topology
local notation "Ω" => SpinConfiguration 2

variable {ν : ProbabilityMeasure Ω} {S : LatticeFamily} {p : RealTest}
    {μ : FieldLaw 2} {a : ℕ → Spacing} {N : ℕ → ℕ}

def factor (hν : IsFreeBoundaryState betaChi ν) (S : LatticeFamily) (p : RealTest)
    (a : Spacing) := (normalization hν a).val * probeNorm ν S p a

private theorem extract (hν : IsFreeBoundaryState betaChi ν)
    (hS : IsRawField S) (hp : p ≠ 0) (ha : Vanishing a)
    (hl : Tendsto (fun j => law ν S (probeUnit ν S p) (a j)) atTop (𝓝 μ)) :
    ∃ (k : ℕ → ℕ) (c : Spacing), StrictMono k ∧
      Tendsto (fun j => factor hν S p (a (k j))) atTop (𝓝 c.val) ∧
      HasFieldLimit atTop (fun j => law ν S (normalization hν) (a (k j)))
        (μ.map (fun ω => c.val • ω)) := by
  obtain ⟨l,ρ,hl',he,_,_⟩ := probe_extract hν hS hp ha
  have := OrderedPhase.fieldLaw_t2Space 2
  have heq : ρ = μ := tendsto_nhds_unique he.1 (hl.comp hl'.tendsto_atTop)
  subst ρ
  have ha' := Ratio.tendsto_atBot_of_vanishing (ha.subseq hl')
  obtain ⟨A,B,hA,_,h⟩ := probe_comparable hν hS hp
  have hb : ∀ᶠ j in atTop, factor hν S p (a (l j)) ∈ Set.Icc A B := ha'.eventually h
  obtain ⟨c,hc,k,hk,ht⟩ := isCompact_Icc.tendsto_subseq' hb.frequently
  refine ⟨l ∘ k,⟨c,hA.trans_le hc.1⟩,hl'.comp hk,ht,?_⟩
  have hz := (ha'.comp hk.tendsto_atTop).eventually (probe_pos hν hS hp)
  let b j := a (l (k j))
  let z := normalization hν
  let u := probeUnit ν S p
  have hv : Tendsto (fun j => (z (b j)).val / (u (b j)).val) atTop (𝓝 c) := by
    refine ht.congr' ?_
    filter_upwards [hz] with j hj
    change 0 < probeNorm ν S p (b j) at hj
    change (z (b j)).val * probeNorm ν S p (b j) = _
    simp only [u,probeUnit,dite_eq_left hj,div_inv_eq_mul]
  have hw : HasFieldLimit atTop (fun j => law ν S u (b j)) μ := by
    refine ⟨he.1.comp hk.tendsto_atTop,fun n f => ?_⟩
    obtain ⟨hi,hj,hm⟩ := he.2 n f
    exact ⟨hi,fun j => hj (k j),hm.comp hk.tendsto_atTop⟩
  have hx : (fun j => law ν S z (b j)) =
      fun j => (law ν S u (b j)).map (fun ω => ((z (b j)).val / (u (b j)).val) • ω) :=
    funext fun j => law_change ν hS u z (b j)
  change HasFieldLimit atTop (fun j => law ν S z (b j)) _
  rw [hx]
  exact fieldLimit_map_smul hw hv

theorem factor_subseq (hν : IsFreeBoundaryState betaChi ν)
    (hS : IsRawField S) (hp : p ≠ 0) (hn : ∀ j, 0 < N j) (ht : Tendsto N atTop atTop)
    (hl : Tendsto (fun j => law ν S (probeUnit ν S p) (reciprocal (N j) (hn j))) atTop (𝓝 μ)) :
    ∃ (k : ℕ → ℕ) (c : Spacing), StrictMono k ∧
      Tendsto (fun j => factor hν S p (reciprocal (N (k j)) (hn (k j)))) atTop (𝓝 c.val) ∧
      HasFieldLimit atTop (fun j => law ν S (normalization hν) (reciprocal (N (k j)) (hn (k j))))
        (μ.map (fun ω => c.val • ω)) ∧ Calibrates (μ.map (fun ω => c.val • ω)) := by
  have ha : Vanishing (fun j => reciprocal (N j) (hn j)) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp ht)
  obtain ⟨k,c,hk,hc,hm⟩ := extract hν hS hp ha hl
  exact ⟨k,c,hk,hc,hm,calibrates hν hS (fun j => hn (k j)) (ht.comp hk.tendsto_atTop) hm⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Letter.Unit
end
