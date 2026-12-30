module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Rescale
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Reorder
import ONModel3D.StatisticalMechanics.PhaseDiagram.Surface
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Averages over the choices of a large cell in terms of a small one,
and sums over a block of translation differences by small cells. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier

open Finset Function MeasureTheory StatisticalMechanics NonGaussian
open StatisticalMechanics.PhaseDiagram.Pressure (box_mem_iff)
open Recovery.Layer.Band (Tree.combine Tree.grid)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open scoped Classical
local notation "Ω" => SpinConfiguration 2

/-- Three shifts by whole small cells. -/
abbrev Triple (n : ℕ) := ↥(box n) × ↥(box n) × ↥(box n)

/-- The total shift, counted from the first small cell. -/
@[expose] def total3 {n : ℕ} (q : Triple n) : Site := fun k => q.1.val k + q.2.1.val k + q.2.2.val k

private abbrev Split (n m : ℕ) := (Fin 3 → Bool) × (Fin 3 → Bool) × (↥(box n) × ↥(box m)) ×
  (↥(box n) × ↥(box m)) × (↥(box n) × ↥(box m))

private def exchange (n m : ℕ) : Split n m ≃ Triple n × Choice m :=
  ⟨fun j => ((j.2.2.1.1,j.2.2.2.1.1,j.2.2.2.2.1),(j.1,j.2.1,j.2.2.1.2,j.2.2.2.1.2,j.2.2.2.2.2)),
    fun y => (y.2.1,y.2.2.1,(y.1.1,y.2.2.2.1),(y.1.2.1,y.2.2.2.2.1),(y.1.2.2,y.2.2.2.2.2)),
    fun _ => rfl,fun _ => rfl⟩

/-- The average over the choices of the large cell. -/
theorem blend_coarse (n m : ℕ) (F : (Fin 3 → Bool) → Site → ℝ) : blend (Tree.combine n m) F =
    ∑ q : Triple n, (((box n).card:ℝ)^3)⁻¹*
      blend m fun e o => F e (node (2*m+1) o fun k => total3 q k - n) := by
  let G := Tree.grid n m
  have hc : ((box (Tree.combine n m)).card:ℝ) = (box n).card*(box m).card := by
    have h := Fintype.card_congr (Tree.grid n m)
    rw [Fintype.card_prod,Fintype.card_coe,Fintype.card_coe,Fintype.card_coe] at h
    exact_mod_cast h.symm
  let w := (64 * ((box (Tree.combine n m)).card:ℝ)^3)⁻¹
  have h₁ : blend (Tree.combine n m) F = ∑ j : Split n m, w*F j.1
      (start (Tree.combine n m) j.2.1 (G j.2.2.1) (G j.2.2.2.1) (G j.2.2.2.2)) := by
    exact (Fintype.sum_equiv (Equiv.prodCongr (Equiv.refl (Fin 3 → Bool)) (Equiv.prodCongr
      (Equiv.refl (Fin 3 → Bool)) (Equiv.prodCongr G (Equiv.prodCongr G G)))) _ _ fun _ => rfl).symm
  have h₂ : ∑ q : Triple n, (((box n).card:ℝ)^3)⁻¹*
      blend m (fun e o => F e (node (2*m+1) o fun k => total3 q k - n)) =
      ∑ y : Triple n × Choice m, (((box n).card:ℝ)^3)⁻¹*((64*((box m).card:ℝ)^3)⁻¹*
        F y.2.1 (node (2*m+1) (base y.2) fun k => total3 y.1 k - n)) := by
    refine Eq.trans ?_ (Fintype.sum_prod_type (α₁ := Triple n) (α₂ := Choice m) _).symm
    refine sum_congr rfl fun q _ => ?_
    rw [blend,mul_sum]
  rw [h₁,h₂]
  refine Fintype.sum_equiv (exchange n m) _ _ fun j => ?_
  have hw : w = (((box n).card:ℝ)^3)⁻¹*(64*((box m).card:ℝ)^3)⁻¹ := by
    simp only [w,hc]
    rw [← mul_inv]
    congr 1
    ring
  rw [hw,mul_assoc]
  refine congrArg (fun o => (((box n).card:ℝ)^3)⁻¹*((64*((box m).card:ℝ)^3)⁻¹*F j.1 o)) (funext fun k => ?_)
  have hv (x : ↥(box n) × ↥(box m)) : (G x).val k = (2*m+1)*x.1.val k + x.2.val k := by
    change (width m • x.1.val + x.2.val) k = _
    simp [width]
  have a₁ := hv j.2.2.1
  have a₂ := hv j.2.2.2.1
  have a₃ := hv j.2.2.2.2
  have hM : ((Tree.combine n m : ℕ):ℤ) = n*(2*m+1)+m := by
    simp only [Tree.combine,width]
    push_cast
    ring
  have hb : base (exchange n m j).2 k = -(m:ℤ) - (if j.2.1 k then 1 else 0) + j.2.2.1.2.val k +
      j.2.2.2.1.2.val k + j.2.2.2.2.2.val k := rfl
  have hs : total3 (exchange n m j).1 k = j.2.2.1.1.val k + j.2.2.2.1.1.val k + j.2.2.2.2.1.val k := rfl
  simp only [start,node]
  rw [a₁,a₂,a₃,hM,hb,hs]
  push_cast
  ring

/-- The first layer of a block in the direction j. -/
@[expose] def front (n : ℕ) (j : Fin 3) : Finset Site := (box n).filter fun u => u j = -(n:ℤ)

/-- Differences by small cells add up to one difference by the block. -/
theorem nabla_block (n s : ℕ) (j : Fin 3) (X : Ω → ℝ) (σ : Ω) :
    ∑ u ∈ box n, nabla s j X (StatisticalMechanics.shift (node s 0 u) σ) =
      nabla ((2*n+1)*s) j (fun σ => ∑ u ∈ front n j, X (StatisticalMechanics.shift (node s 0 u) σ)) σ := by
  let f (u : Site) : ℝ := X (StatisticalMechanics.shift (node s 0 u) σ)
  let d : Site := Pi.single j 1
  let D : Site := Pi.single j (2*n+1)
  have h₁ (u : Site) : X (StatisticalMechanics.shift (jump s j) (StatisticalMechanics.shift (node s 0 u) σ)) =
      f (u + d) := by
    rw [Stiffness.Stem.shift_shift]
    refine congrArg (fun v => X (StatisticalMechanics.shift v σ)) (funext fun k => ?_)
    by_cases hk : k = j
    · subst k
      simp only [node,jump,d,Pi.add_apply,Pi.single_eq_same,Pi.zero_apply]
      ring
    · simp [node,jump,d,hk]
  have h₂ (u : Site) : X (StatisticalMechanics.shift (node s 0 u)
      (StatisticalMechanics.shift (jump ((2*n+1)*s) j) σ)) = f (u + D) := by
    rw [Stiffness.Stem.shift_shift]
    refine congrArg (fun v => X (StatisticalMechanics.shift v σ)) (funext fun k => ?_)
    by_cases hk : k = j
    · subst k
      simp only [node,jump,D,Pi.add_apply,Pi.single_eq_same,Pi.zero_apply]
      push_cast
      ring
    · simp [node,jump,D,hk]
  unfold nabla
  simp only [h₁,h₂,sum_sub_distrib]
  let U := (box n).filter fun u => ¬u j = -(n:ℤ)
  let U' := (box n).filter fun u => ¬u j = (n:ℤ)
  have e₁ : ∑ u ∈ box n, f u = ∑ u ∈ front n j, f u + ∑ u ∈ U, f u :=
    (sum_filter_add_sum_filter_not (box n) (fun u => u j = -(n:ℤ)) f).symm
  have e₂ : ∑ u ∈ box n, f (u+d) = ∑ u ∈ (box n).filter (fun u => u j = (n:ℤ)), f (u+d) +
      ∑ u ∈ U', f (u+d) :=
    (sum_filter_add_sum_filter_not (box n) (fun u => u j = (n:ℤ)) fun u => f (u+d)).symm
  have hd (k : Fin 3) : d k = if k = j then 1 else 0 := by simp [d,Pi.single_apply]
  have hD (k : Fin 3) : D k = if k = j then 2*(n:ℤ)+1 else 0 := by simp [D,Pi.single_apply]
  have e₃ : ∑ u ∈ U', f (u+d) = ∑ u ∈ U, f u := by
    refine sum_nbij' (fun u => u + d) (fun u => u - d) (fun u hu => ?_) (fun u hu => ?_)
      (fun u _ => add_sub_cancel_right u d) (fun u _ => sub_add_cancel u d) fun u _ => rfl
    · obtain ⟨hb,hn⟩ := mem_filter.mp hu
      have hb' := (box_mem_iff _ _).mp hb
      refine mem_filter.mpr ⟨(box_mem_iff _ _).mpr fun k => ?_,?_⟩
      · have := hb' k
        rw [Pi.add_apply,hd]
        split_ifs with hk
        · subst k
          omega
        · omega
      · have := hb' j
        rw [Pi.add_apply,hd,ite_eq_left rfl]
        omega
    · obtain ⟨hb,hn⟩ := mem_filter.mp hu
      have hb' := (box_mem_iff _ _).mp hb
      refine mem_filter.mpr ⟨(box_mem_iff _ _).mpr fun k => ?_,?_⟩
      · have := hb' k
        rw [Pi.sub_apply,hd]
        split_ifs with hk
        · subst k
          omega
        · omega
      · have := hb' j
        rw [Pi.sub_apply,hd,ite_eq_left rfl]
        omega
  have e₄ : ∑ u ∈ front n j, f (u+D) = ∑ u ∈ (box n).filter (fun u => u j = (n:ℤ)), f (u+d) := by
    let v : Site := Pi.single j (2*(n:ℤ))
    have hv (k : Fin 3) : v k = if k = j then 2*(n:ℤ) else 0 := by simp [v,Pi.single_apply]
    refine sum_nbij' (fun u => u + v) (fun u => u - v) (fun u hu => ?_) (fun u hu => ?_)
      (fun u _ => add_sub_cancel_right u v) (fun u _ => sub_add_cancel u v) fun u _ => ?_
    · obtain ⟨hb,hn⟩ := mem_filter.mp hu
      have hb' := (box_mem_iff _ _).mp hb
      refine mem_filter.mpr ⟨(box_mem_iff _ _).mpr fun k => ?_,?_⟩
      · have := hb' k
        rw [Pi.add_apply,hv]
        split_ifs with hk
        · subst k
          omega
        · omega
      · rw [Pi.add_apply,hv,ite_eq_left rfl]
        omega
    · obtain ⟨hb,hn⟩ := mem_filter.mp hu
      have hb' := (box_mem_iff _ _).mp hb
      refine mem_filter.mpr ⟨(box_mem_iff _ _).mpr fun k => ?_,?_⟩
      · have := hb' k
        rw [Pi.sub_apply,hv]
        split_ifs with hk
        · subst k
          omega
        · omega
      · rw [Pi.sub_apply,hv,ite_eq_left rfl]
        omega
    · refine congrArg f (funext fun k => ?_)
      simp only [Pi.add_apply,hd,hD,hv]
      split_ifs <;> ring
  rw [e₁,e₂,e₃,e₄]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier
end
