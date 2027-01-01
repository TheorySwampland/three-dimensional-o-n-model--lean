module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Add
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Rank

/-! Only the subtree containing the observation transports a test. All other subtrees keep a common local replacement. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator

open Critical StatisticalMechanics Stress.Fixed NonGaussian MeasureTheory Finset
open scoped Classical
local notation "Ω" => SpinConfiguration 2

variable {ν : ProbabilityMeasure Ω} {P Q : Set Site} {X Y U V Z : Observable}
    {K M L N : ℝ}

variable {I : Type} {f g v : I → Observable}

structure Load (ν : ProbabilityMeasure Ω) (P : Set Site)
    (v f : I → Observable) (b : Prop) (K : ℝ) : Prop where
  off : ¬ b → Plain ν P f K
  on : b → Opened ν P v f K

namespace Load

variable {b a : Prop}

theorem mono (h : Load ν P v f b K) (hp : P ⊆ Q) (hk : K ≤ L) :
    Load ν Q v f b L :=
  ⟨fun hb => (h.off hb).mono hp hk,fun hb => (h.on hb).mono hp hk⟩

theorem anywhere (h : Load ν P v f b K) (hν : IsFreeBoundaryState betaChi ν) (u : Site) :
    Load ν ((u+·) '' P) v (fun i => f i ∘ StatisticalMechanics.shift u) b K :=
  ⟨fun hb => (h.off hb).translated hν u,fun hb => (h.on hb).translated hν u⟩

theorem add (h : Load ν P v f b K) (k : Load ν P v g b L)
    (hv : ∀ i, IsBoundedObservable (v i)) :
    Load ν P v (fun i => f i + g i) b (K+L) :=
  ⟨fun hb => (h.off hb).add (k.off hb),fun hb => (h.on hb).add (k.on hb) hv⟩

theorem sum {ι : Type} (J : Finset ι) {F : ι → I → Observable} {C : ι → ℝ}
    (h : ∀ j ∈ J, Load ν P v (F j) b (C j)) (hv : ∀ i, IsBoundedObservable (v i)) :
    Load ν P v (fun i => ∑ j ∈ J, F j i) b (∑ j ∈ J, C j) :=
  ⟨fun hb => Plain.sum _ fun j hj => (h j hj).off hb,
    fun hb => Opened.sum _ (fun j hj => (h j hj).on hb) hv⟩

theorem rank_term [Nonempty I] (h : Load ν P v f b K) (hX : Exchange ν P X Y)
    (hU : Exchange ν Pᶜ U V) (hx : ∀ σ, |Y σ| ≤ L) (hu : ∀ σ, |V σ| ≤ L)
    {c : ℝ} (hc : |c| ≤ 2) :
    Load ν P v (fun i => rank ν X U c (f i)) b (2*L^2*K) :=
  ⟨fun hb => (h.off hb).rank_term hX hU hx hu hc,
   fun hb => (h.on hb).rank_term hX hU hx hu hc⟩

theorem mul [Nonempty I] (h : Load ν P v f b K) (k : Load ν Q v g a L)
    (hd : Disjoint P Q) (hn : b → ¬a) :
    Load ν (P ∪ Q) v (fun i => f i * g i) (b ∨ a) (K*L) := by
  refine ⟨fun hb => (h.off (fun hh => hb (.inl hh))).mul (k.off (fun hh => hb (.inr hh))) hd,?_⟩
  rintro (hb|ha)
  · exact (h.on hb).mul (k.off (hn hb)) hd
  rw [Set.union_comm,mul_comm K L,show (fun i => f i * g i) = (fun i => g i * f i) from
    funext fun _ => mul_comm ..]
  exact (k.on ha).mul (h.off (fun hb => hn hb ha)) hd.symm

theorem prod [Nonempty I] {ι : Type} (J : Finset ι) {D : ι → Set Site}
    {F : ι → I → Observable} {C : ι → ℝ} {H : ι → Prop}
    (hd : Set.PairwiseDisjoint (J : Set ι) D)
    (h : ∀ i ∈ J, Load ν (D i) v (F i) (H i) (C i))
    (hu : ∀ i ∈ J, ∀ j ∈ J, i ≠ j → H i → ¬H j) :
    Load ν (⋃ i ∈ J, D i) v (fun t => ∏ i ∈ J, F i t) (∃ i ∈ J, H i) (∏ i ∈ J, C i) := by
  induction J using Finset.induction_on with
  | empty =>
    simp only [prod_empty,notMem_empty,false_and,exists_false]
    exact ⟨fun _ => Plain.one,False.elim⟩
  | @insert i J hi ih =>
    have hs : (J : Set ι) ⊆ ↑(insert i J) := Finset.coe_subset.mpr (subset_insert ..)
    have hx : (∃ j ∈ insert i J, H j) ↔ H i ∨ ∃ j ∈ J, H j := by
      simp only [Finset.mem_insert,or_and_right,exists_or,exists_eq_left]
    simp only [prod_insert hi,Finset.set_biUnion_insert,hx]
    refine (h i (mem_insert_self ..)).mul
      (ih (fun _ ha _ hb hij => hd (hs ha) (hs hb) hij) (fun _ hj => h _ (mem_insert_of_mem hj))
        (fun _ hj _ hk => hu _ (mem_insert_of_mem hj) _ (mem_insert_of_mem hk))) ?_ ?_
    · refine Set.disjoint_left.mpr ?_
      intro x hx hy
      simp only [Set.mem_iUnion] at hy
      obtain ⟨j,hj,hy⟩ := hy
      exact Set.disjoint_left.mp
        (hd (mem_insert_self ..) (mem_insert_of_mem hj) (ne_of_mem_of_not_mem hj hi).symm) hx hy
    rintro hh ⟨j,hj,hj'⟩
    exact hu i (mem_insert_self ..) j (mem_insert_of_mem hj)
      (ne_of_mem_of_not_mem hj hi).symm hh hj'

end Load

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator
end
