module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Contact.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Boundary

/-! # Exact evaluation of the translated edge stencils

The velocity entering the kernel is always evaluated at a neighbor.
Only on a marked shell is it replaced by the corresponding constant. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Hole

open Critical NonGaussian QFTInfra.Foundation Stress.Fixed.Construction
open Selection.Observation.Estimate
open Discrete (Raw moment vector diff)
open Discrete.Cover (Layout box_le shift_plus shift_minus)
open Ward.Detector (point)
open Trace (Motion)
open Stress.Fixed.Construction.Displacement renaming step → axis

variable {n d r H m L M : ℕ} {x : Fin n → Site} {y z : Site}
open Discrete (edge)

private theorem edge_shell (a : Spacing) (v : Fin 3 → Site → ℝ) (c : Site)
    (hm : 0 < m) (f : Fin 3 → Site → ℝ)
    (hf : ∀ z ∈ offsets m, ∀ i j,
      Discrete.radial a v j (c+z+axis i) = f j (z+axis i) ∧
      Discrete.radial a v j (c+z-axis i) = f j (z-axis i)) (z : Site) (i j : Fin 3) :
    edge a (fun y => Contact.cut m (y-c)) v i j (c+z) =
      if z ∈ offsets m then kernel a m f i j z else 0 := by
  have hp : c+z+axis i-c = z+axis i := by abel
  have hn : c+z-axis i-c = z-axis i := by abel
  by_cases hz : z ∈ offsets m
  · rw [ite_eq_left hz,edge,hp,hn,add_sub_cancel_left,(hf z hz i j).1,(hf z hz i j).2]
    rfl
  rw [ite_eq_right hz]
  apply Discrete.edge_zero <;> simp only [hp,hn,add_sub_cancel_left]
  all_goals
    by_cases h : z ∈ box (2*m+1)
    · have he : z ∈ box (m-1) := by_contra fun e => hz (Finset.mem_sdiff.mpr ⟨h,e⟩)
      have ht := Contact.cut_one hm (box_le (Nat.sub_le m 1) he)
      have hu := Contact.cut_one hm (box_le (by omega : m-1+1 ≤ m)
        (Displacement.add_mem he (Displacement.step_mem i)))
      have hv := Contact.cut_one hm (box_le (by omega : m-1+1 ≤ m)
        (Displacement.add_mem he (Displacement.negative_mem i)))
      first | exact hu.trans ht.symm | simpa only [sub_eq_add_neg] using hv.trans ht.symm
    have ht := Contact.cut_zero hm (show z ∉ box (2*m) from fun e =>
      h (box_le (Nat.le_succ _) e))
    first | exact (Contact.inactive hm h i).1.trans ht.symm
          | exact (Contact.inactive hm h i).2.trans ht.symm

variable (ν : Mesh.Grid.Law) (a : Spacing) (U : Raw) (l : Fin n → Fin 2)

def charge (x : Fin n → Site) (χ : Site → ℝ) (v : Fin 3 → Site → ℝ) (y : Site) :=
  ∑ j, ∑ i, edge a χ v i j y * moment ν l x (Discrete.tensor a U i j) y

private theorem shell_sum (x : Fin n → Site) (v : Fin 3 → Site → ℝ) (c : Site)
    (hm : 0 < m) (f : Fin 3 → Site → ℝ)
    (hf : ∀ z ∈ offsets m, ∀ i j,
      Discrete.radial a v j (c+z+axis i) = f j (z+axis i) ∧
      Discrete.radial a v j (c+z-axis i) = f j (z-axis i)) :
    HasSum (fun y => a.val^3 * charge ν a U l x (fun t => Contact.cut m (t-c)) v y)
      (shell ν a U l x m c f) := by
  refine (Equiv.addLeft c).hasSum_iff.mp ?_
  let g := fun z => a.val^3 * charge ν a U l x (fun t => Contact.cut m (t-c)) v (c+z)
  have hz (z) (h : z ∉ offsets m) : g z = 0 := by
    simp [g,charge,edge_shell a v c hm f hf,h]
  have he : ∑ z ∈ offsets m, g z = shell ν a U l x m c f := by
    unfold shell
    refine Finset.sum_congr rfl fun z h => ?_
    simp only [g,charge,Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
    rw [edge_shell a v c hm f hf,ite_eq_left h,Discrete.tensor,Discrete.moment_smul]
    have ha : 0 < a.val := a.property
    field_simp
  rw [← he]
  exact hasSum_sum_of_ne_finset_zero hz

theorem charge_mask (x : Fin n → Site) (L m : ℕ) (v : Fin 3 → Site → ℝ) (y : Site) :
    charge ν a U l x (mask L m x) v y =
      charge ν a U l x (fun t => Contact.cut L (t-0)) v y -
        ∑ k, charge ν a U l x (fun t => Contact.cut m (t-x k)) v y := by
  have he (i j : Fin 3) : edge a (mask L m x) v i j y =
      edge a (fun t => Contact.cut L (t-0)) v i j y -
        ∑ k, edge a (fun t => Contact.cut m (t-x k)) v i j y := by
    let D : (Site → ℝ) →ₗ[ℝ] ℝ := {
      toFun := fun χ => edge a χ v i j y
      map_add' := by intros; simp only [edge,Pi.add_apply]; ring
      map_smul' := by intros; simp only [edge,Pi.smul_apply,smul_eq_mul,RingHom.id_apply]; ring }
    have em : mask L m x = (fun t => Contact.cut L (t-0)) -
        ∑ k, (fun t => Contact.cut m (t-x k)) := by
      funext t
      simp [mask,Finset.sum_apply]
    exact (congrArg D em).trans (by rw [map_sub,map_sum]; rfl)
  unfold charge
  rw [Finset.sum_comm (f := fun k j => ∑ i,
    edge a (fun t => Contact.cut m (t-x k)) v i j y * moment ν l x (Discrete.tensor a U i j) y)]
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm,← Finset.sum_sub_distrib]
  simp only [he,sub_mul,Finset.sum_mul]

variable (q : Motion)

theorem field_increment (p : Point 2) (z : Site) (j : Fin 3) :
    localField q a p j z = q.field (p+point a z) j - q.field p j := by
  cases q
  · simp [localField,linear,Trace.Motion.field]
  rfl

def adjusted (q : Motion) (a : Spacing) (v : Fin 3 → Site → ℝ) :=
  match q with
  | .dilation => v
  | .special => correction a v

theorem radial_adjusted (v : Fin 3 → Site → ℝ) (y : Site) (j : Fin 3) :
    Discrete.radial a (adjusted q a v) j y = q.field (point a y) j - v j y :=
  by
    cases q with
    | dilation => rfl
    | special => exact radial_correction a v j y

theorem edge_sum (p : Layout d H M x) (hr : 3*r ≤ d) (hm : 1 ≤ m)
    (hw : 2*m+2 ≤ H/4) (hc : ∀ i, x i ∈ box (L/4)) (hL : 16*H ≤ L) :
    HasSum (fun y => a.val^3 * charge ν a U l x (mask L m x)
      (adjusted q a (flow H r x (marks q a x))) y)
      (exterior ν q a U l x L - interior ν q a U l x m) := by
  let v := marks q a x
  let D := adjusted q a (flow H r x v)
  have hL₀ : 0 < L := by have := p.wide; omega
  have he : HasSum (fun y => a.val^3 * charge ν a U l x (fun t => Contact.cut L (t-0)) D y)
      (exterior ν q a U l x L) := by
    refine shell_sum ν a U l x D 0 hL₀ _ ?_
    intro z hz i j
    have h := (Finset.mem_sdiff.mp hz).2
    have hu (t : Site) (ht : t ∉ box (L-2)) :
        Discrete.radial a D j (0+t) = localField q a 0 j t := by
      rw [zero_add,field_increment,zero_add]
      have h₀ : q.field 0 = 0 := by
        cases q <;> simp [Trace.Motion.field,UniqueCFT.wardVector,UniqueCFT.sqLength]
      rw [h₀,Pi.zero_apply,sub_zero]
      exact (radial_adjusted a q _ _ _).trans (by rw [flow_off p hr hc hL v ht j,sub_zero])
    rw [add_assoc,add_sub_assoc]
    constructor
    · apply hu
      intro ht
      have hd := Displacement.add_mem ht (Displacement.negative_mem i)
      rw [add_neg_cancel_right] at hd
      exact h (box_le (by omega) hd)
    apply hu
    intro ht
    have hd := Displacement.add_mem ht (Displacement.step_mem i)
    rw [sub_add_cancel] at hd
    exact h (box_le (by omega) hd)
  have hi (k : Fin n) : HasSum
      (fun y => a.val^3 * charge ν a U l x (fun t => Contact.cut m (t-x k)) D y)
      (shell ν a U l x m (x k) (localField q a (point a (x k)))) := by
    refine shell_sum ν a U l x D (x k) hm _ ?_
    intro z hz i j
    have h := (Finset.mem_sdiff.mp hz).1
    have hu (t : Site) (ht : t ∈ box (H/4)) :
        Discrete.radial a D j (x k+t) = localField q a (point a (x k)) j t := by
      have hx : x k+t-x k ∈ box (H/4) := by rw [add_sub_cancel_left]; exact ht
      have hp : point a (x k+t) = point a (x k) + point a t := by
        funext b; simp [point,mul_add]
      unfold D
      rw [radial_adjusted,flow_near p hr v k _ hx,hp,field_increment]
      rfl
    rw [add_assoc,add_sub_assoc]
    constructor
    · exact hu _ (box_le (show 2*m+1+1 ≤ H/4 from hw) (Displacement.add_mem h (Displacement.step_mem i)))
    rw [sub_eq_add_neg z]
    exact hu _ (box_le (show 2*m+1+1 ≤ H/4 from hw) (Displacement.add_mem h (Displacement.negative_mem i)))
  apply (he.sub (hasSum_sum (s := Finset.univ) fun k _ => hi k)).congr_fun
  intro y
  simp only [charge_mask,mul_sub,Finset.mul_sum,D,v]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Hole
end
