module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Subspace.Transform.Bound
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Subspace.Transform.Correction

/-! Restriction of the transformed table to the actual sets of sites. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Subspace

open Finset MeasureTheory Table.Partition Terminal

variable {N : ℕ+} {i j : Fin N} {ν : ProbabilityMeasure (SpinConfiguration N)}
    {A ε b : ℝ} {R r k n : ℕ} {p : ℤ} {M : Mesh A R r p ε}
    {S : Finset Site} {T : Finset (Fin n)}

def Covers (A : ℝ) (R r : ℕ) (p : ℤ) (T : Finset (Fin n)) (S : Finset Site) : Prop :=
  ∀ e, zone A R r p (e ∈ T) ⊆ S

theorem Mesh.covers (M : Mesh A R r p ε) :
    Covers A R r p (∅ : Finset (Fin n)) M.whole :=
  fun _ => by simpa only [notMem_empty] using M.whole_cover

theorem Mesh.covers_all (M : Mesh A R r p ε) (T : Finset (Fin n)) :
    Covers A R r p T (front₀ p 0 R R) := by
  intro e
  by_cases he : e ∈ T
  · simp only [he]
    intro x hx
    have h := mem_front₀.mp (M.far_range (M.far_cover hx))
    rw [mem_front₀]
    omega
  · simpa only [he] using M.whole_cover.trans M.whole_range

theorem Covers.area_le (hc : Covers A R r p T S)
    {f : (Fin n → Site) → ℝ} {F : (Fin n → ↥S) → ℝ}
    (he : ∀ x, (∀ e, (x e).val ∈ zone A R r p (e ∈ T)) → f (fun e => (x e).val) = F x) :
    area A R r p T f ≤ size F := by
  let U := Fintype.piFinset (fun e => zone A R r p (e ∈ T))
  let g (x : ↥U) (e : Fin n) : ↥S := ⟨x.val e, hc e (Fintype.mem_piFinset.mp x.property e)⟩
  have hg : Function.Injective g := fun x y hxy =>
    Subtype.ext (funext fun e => congrArg Subtype.val (congrFun hxy e))
  refine le_trans ?_ (size_restrict hg F)
  unfold area size
  rw [← sum_coe_sort U (fun x => f x ^ 2)]
  exact le_of_eq (congrArg Real.sqrt (sum_congr rfl fun x _ =>
    congrArg (· ^ 2) (he (g x) (Fintype.mem_piFinset.mp x.property))))

namespace Basis

variable (P : Basis M k b)

theorem correction_le (hS : M.whole ⊆ S) (hc : Covers A R r p T S) (hn : 2 ≤ n)
    (E : (SpinConfiguration N → ℝ) → ℝ) (F : (Fin n → ↥S) → ℝ)
    (he : ∀ y, (∀ e ∉ T, (y e).val ∈ M.whole) → zero i j ν R S y = F y) :
    area A R r p T (correction (state ν.toMeasure) E (signalAt i j ν R)
      (P.projected (signalAt i j ν R)) T) ≤ size (act (Action.pass (P.matrix S) Tᶜ) F - F) := by
  refine hc.area_le fun x hx => ?_
  rw [P.correction_eq hS hn]
  refine P.pass_mask T x (fun e h => M.whole_cover ?_) he
  simpa only [h] using hx e

theorem correction_slot (hn : 2 ≤ n) (E : (SpinConfiguration N → ℝ) → ℝ) (a : Fin n)
    {δ : ℝ} (h : Bound (Tensor.slot a (zero i j ν R M.whole)) δ) :
    Table.Symmetric.OpBound a (fun x : Fin n → ↥(zone A R r p False) =>
      correction (state ν.toMeasure) E (signalAt i j ν R) (P.projected (signalAt i j ν R)) ∅
        (fun e => (x e).val)) (δ+δ) := by
  let e : ↥(zone A R r p False) → ↥M.whole := fun x => ⟨x.val, M.whole_cover x.property⟩
  have he : Function.Injective e := fun _ _ h => Subtype.ext (congrArg (fun x : ↥M.whole => x.val) h)
  let L := Action.pass (P.matrix M.whole) (∅ : Finset (Fin n))ᶜ
  let F := zero i j ν R M.whole (r := n)
  have hl (a) : Bound (L a) 1 := Action.bound_pass (P.complement_bound Subset.rfl) _ a
  have hd : Bound (Tensor.slot a (act L F - F)) (δ+δ) := bound_sub (slot_act hl h) h
  have ht : (fun x : Fin n → ↥(zone A R r p False) =>
      correction (state ν.toMeasure) E (signalAt i j ν R) (P.projected (signalAt i j ν R)) ∅
        (fun a => (x a).val)) = fun x => (act L F - F) (e ∘ x) :=
    funext fun x => P.correction_eq Subset.rfl hn E ∅ (e ∘ x)
  rw [ht]
  exact (slot_restrict he hd).2

end Basis

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Subspace
end
