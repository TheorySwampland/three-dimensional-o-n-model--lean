module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Height.First
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Walk.Total

/-! Cut a spatial word immediately before its first hit. The suffix
may be empty. On the strict prefix the chosen test must hold at
every site, including sites visited more than once. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge

open scoped ENNReal

variable {I : Type} {hit good : I → Prop}

abbrev Cut (hit good : I → Prop) :=
  {p : List I × I // hit p.2 ∧ (∀ x ∈ p.1, ¬ hit x) ∧ ∀ x ∈ p.1, good x}

namespace Cut

def word (p : Cut hit good) (v : List I) := p.val.1 ++ p.val.2 :: v

theorem valid (p : Cut hit good) (v : List I) : Height.First hit good (p.word v) :=
  (Height.first_iff_at p.property.2.1 p.property.1).mpr p.property.2.2

theorem unique {p q : List I} {i j : I} {u v : List I} (hi : hit i) (hj : hit j)
    (hp : ∀ x ∈ p, ¬hit x) (hq : ∀ x ∈ q, ¬hit x)
    (he : p ++ i :: u = q ++ j :: v) : p = q ∧ i = j ∧ u = v := by
  induction p generalizing q with
  | nil =>
    cases q with
    | nil => exact ⟨rfl,List.cons.inj he⟩
    | cons x q =>
      have hx : i = x := (List.cons.inj he).1
      exact (hq x List.mem_cons_self (hx ▸ hi)).elim
  | cons x p ih =>
    cases q with
    | nil =>
      have hx : x = j := (List.cons.inj he).1
      exact (hp x List.mem_cons_self (hx.symm ▸ hj)).elim
    | cons y q =>
      obtain ⟨rfl,h⟩ := List.cons.inj he
      obtain ⟨rfl,h'⟩ := ih (fun _ h => hp _ (List.mem_cons_of_mem _ h))
        (fun _ h => hq _ (List.mem_cons_of_mem _ h)) h
      exact ⟨rfl,h'⟩

theorem injective : Function.Injective
    (fun p : Cut hit good × List I => p.1.word p.2) := by
  rintro ⟨p,v⟩ ⟨q,w⟩ he
  obtain ⟨hl,hj,hw⟩ := unique p.property.1 q.property.1 p.property.2.1 q.property.2.1 he
  exact Prod.ext (Subtype.ext (Prod.ext hl hj)) hw

theorem prefix_injective : Function.Injective (fun p : Cut hit good => p.word []) := by
  intro p q he
  exact congrArg Prod.fst (injective (hit := hit) (good := good) (a₁ := (p,[])) (a₂ := (q,[])) he)

theorem sum (f : List I → ℝ≥0∞) :
    (∑' w : {w : List I // Height.First hit good w}, f w.val) =
      ∑' p : Cut hit good, ∑' v, f (p.word v) := by
  let e : Cut hit good × List I → {w : List I // Height.First hit good w} :=
    fun p => ⟨p.1.word p.2,p.1.valid p.2⟩
  have he : Function.Bijective e := by
    refine ⟨fun _ _ h => injective (congrArg Subtype.val h),?_⟩
    rintro ⟨w,h⟩
    obtain ⟨p,j,v,rfl,hj,hp,hg⟩ := h.split
    exact ⟨(⟨(p,j),hj,hp,hg⟩,v),rfl⟩
  rw [← (Equiv.ofBijective e he).tsum_eq (fun w => f w.val),← tsum_prod]
  rfl

theorem supported (f : List I → ℝ≥0∞) (h : ∀ w, f w ≠ 0 → Height.First hit good w) :
    (∑' w, f w) = ∑' p : Cut hit good, ∑' v, f (p.word v) := by
  rw [← sum]
  exact (tsum_subtype_eq_of_support_subset
    (s := {w | Height.First hit good w}) (fun w hw => h w hw)).symm

end Cut

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge
end
