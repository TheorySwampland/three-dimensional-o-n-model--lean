module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Response.Vector.Wire
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Ring.Face
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Ring.Patch
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Ring.Certificate.Identify
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Thin.Power.Series

/-! Cover the outer wire by a fixed number of small cubes. Only
bonds crossing into the wire need to retain the common outer label.
All other bonds on the far side become loops and cancel. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Response.Vector.Face

open Critical StatisticalMechanics StatisticalMechanics.PhaseDiagram
open NonGaussian (betaChi)
open NonGaussian.Threshold (betaChi_pos)
open NonGaussian.Bridge (freeGraph response response_comm)
open Thermal.Ring (identify)
open Ring.Patch (root τ oneRoot fixed tau_eq_fixed)
open Length
open Length.Weak (left mem_left)

variable {l m N R : ℕ} {H : ℝ}

open Pressure (box_mem_iff step_mem_box_succ)
open Ring.Lattice.Certificate (fourier_identify fourier_loops)
open Stress.Fixed.Construction.WallGate.Thin.Power (swap_le)

abbrev Index := Ring.Face.Index 65

def center (R : ℕ) (j : Index) : Site := Ring.Face.center 65 R j

def piece (R N : ℕ) (j : Index) : Finset ↥(box N) :=
  Finset.univ.filter fun x => x.val - center R j ∈ box R

theorem member {j : Index} {x : ↥(box N)} :
    x ∈ piece R N j ↔ x.val - center R j ∈ box R := by simp [piece]

theorem normal (R : ℕ) (j : Index) :
    (center R j j.1.1).natAbs = 65*R := Ring.Face.center_normal ..

theorem far (hr : 1 ≤ R) (N : ℕ) (j : Index) : piece R N j ⊆ outside (64*R) N := by
  intro x hx
  apply outside_iff.mpr
  intro hi
  have he := normal R j
  have hm := (box_mem_iff _ _).mp (member.mp hx) j.1.1
  have ht := (box_mem_iff _ _).mp hi j.1.1
  rw [Pi.sub_apply] at hm
  omega

theorem location {z : Site} {u : ℕ} (hr : 1 ≤ R) (hz : z ∈ box (3*R))
    (hu : u ≤ R) (N : ℕ) (j : Index) :
    ∃ c : Site, ∃ r : ℕ, 1 ≤ r ∧ (∀ x ∈ piece R N j, x.val-c ∈ box r) ∧
      ∃ i : Fin 3, (30:ℤ)*r+u ≤ |c i-z i| := by
  refine ⟨center R j,R,hr,fun _ hx => member.mp hx,j.1.1,?_⟩
  have he := normal R j
  have hm := (box_mem_iff _ _).mp hz j.1.1
  rw [Int.abs_eq_natAbs]
  omega

theorem many (hr : 1 ≤ R) (hN : 66*R ≤ N) (j : Index) :
    (piece R N j).Nontrivial := by
  let c := center R j
  let e : Site := Pi.single 0 1
  have hc : c ∈ box (65*R) := Ring.Face.center_mem 65 R j
  have he : ‖e‖ = 1 := by rw [show e = Pi.single 0 1 from rfl, Pi.norm_single,norm_one]
  have hy : c+e ∈ box N := by
    apply Cut.box_subset hN
    rw [mem_box_norm]
    have ht := mem_box_norm.mp hc
    push_cast at ht ⊢
    linarith only [ht,he,norm_add_le c e,show (1:ℝ) ≤ R from Nat.one_le_cast.mpr hr]
  refine ⟨⟨c,Cut.box_subset (by omega : 65*R ≤ N) hc⟩,member.mpr ?_,
    ⟨c+e,hy⟩,member.mpr ?_,?_⟩
  · change c-c ∈ box R
    simp [mem_box_norm]
  · change (c+e)-c ∈ box R
    rw [add_sub_cancel_left,mem_box_norm,he]
    exact Nat.one_le_cast.mpr hr
  · intro h
    have hu : c = c+e := congrArg Subtype.val h
    have hz : e = 0 := add_left_cancel (by rw [add_zero]; exact hu.symm : c+e = c+0)
    simp [hz] at he

def belt (R N : ℕ) : Finset ↥(box N) := by
  classical
  exact Finset.univ.filter fun x => ∃ j : Index, x ∈ piece R N j

theorem mem_belt {x : ↥(box N)} : x ∈ belt R N ↔ ∃ j, x ∈ piece R N j := by
  simp only [belt,Finset.mem_filter,Finset.mem_univ,true_and]

theorem cover (hr : 1 ≤ R) {i : ↥(box N)}
    (hi : i ∈ outside (64*R) N) (hx : i.val ∈ box (65*R)) : i ∈ belt R N := by
  let x : ↥(box (65*R)) := ⟨i.val,hx⟩
  have hf := outside_iff.mp hi
  have hm : x ∈ Ring.Face.outer 65 R := Ring.Face.mem_outer.mpr hf
  obtain ⟨j,hj⟩ := Ring.Face.cover (K := 65) (R := R) (x := x) (by decide) hr hm
  have hd := Ring.Face.near_radius j hj
  exact mem_belt.mpr ⟨j,member.mpr (mem_box_norm.mpr hd)⟩

section
variable {V E : Type} [DecidableEq V] [Fintype V] [Fintype E]
    (g : NonGaussian.Bridge.Graph V E) {A B T : Finset V}

private theorem enlarge (hT : T ⊆ B) (hd : Disjoint A B) :
    τ g T A ≤ τ g B A := by
  let f (z : Option (Option V)) := z.elim none (fun y => y.elim (some none) (root B A))
  have hf : f ∘ root T A = root B A := by
    funext i
    by_cases hi : i ∈ T
    · simp [root,hi,hT hi,f]
    by_cases ha : i ∈ A
    · simp [root,hi,ha,f,Finset.disjoint_left.mp hd ha]
    simp [root,hi,ha,f]
  have hg : identify (identify g (root T A)) f = identify g (root B A) :=
    congrArg (identify g) hf
  have h := fourier_identify (identify g (root T A)) f none (some none) 1
  rw [hg,pow_one,pow_one] at h
  exact h

private theorem shrink (hT : T ⊆ B)
    (hl : ∀ e, g.left e ∈ B → g.right e ∉ B → g.left e ∈ T)
    (hr : ∀ e, g.right e ∈ B → g.left e ∉ B → g.right e ∈ T) :
    τ g B A ≤ τ g T A := by
  let G := identify g (root B A)
  let H := identify g (root T A)
  let J (e : E) := if g.left e ∈ B ∧ g.right e ∈ B then 0 else g.coupling e
  have hj (e : E) : 0 ≤ J e ∧ J e ≤ g.coupling e := by
    unfold J
    split
    · exact ⟨le_rfl,g.nonneg e⟩
    · exact ⟨g.nonneg e,le_rfl⟩
  have hloop (e : E) (he : g.coupling e ≠ J e) : G.charge e = 1 := by
    by_cases h : g.left e ∈ B ∧ g.right e ∈ B
    · simp [G,NonGaussian.Bridge.Graph.charge,identify,root,h.1,h.2]
    exact (he (ite_eq_right h).symm).elim
  have eq (x : V) (h : x ∈ B → x ∈ T) : root B A x = root T A x := by
    simp only [root, show x ∈ B ↔ x ∈ T from ⟨h,fun ht => hT ht⟩]
  have ha (z) : XY.angleWeight G.charge J 1 z = XY.angleWeight H.charge J 1 z := by
    rw [XY.angleWeight,XY.angleWeight]
    refine congrArg Real.exp (Finset.sum_congr rfl fun e _ => ?_)
    by_cases h : g.left e ∈ B ∧ g.right e ∈ B
    · rw [show J e = 0 from ite_eq_left h,zero_mul,zero_mul]
    have hx := eq (g.left e) (fun hi => hl e hi (fun hj => h ⟨hi,hj⟩))
    have hy := eq (g.right e) (fun hi => hr e hi (fun hj => h ⟨hj,hi⟩))
    have he : G.charge e = H.charge e := by
      simp only [G,H,NonGaussian.Bridge.Graph.charge,identify,Function.comp_apply,hx,hy]
    rw [he]
  let p := XY.evaluation (none : Option (Option V)) / XY.evaluation (some none)
  refine (fourier_loops G.charge hloop p).trans_le (le_trans (le_of_eq ?_)
    (FixedCenter.Four.Word.fourier_mono H.charge (fun e => (hj e).1) (fun e => (hj e).2) p))
  rw [XY.fourier,XY.fourier,XY.coefficient,XY.coefficient,XY.partition,XY.partition]
  simp only [ha]

private theorem sum (hd : Disjoint A B) (F : Index → Finset V)
    (hs : ∀ j, F j ⊆ B) (hc : ∀ x ∈ B, ∃ j, x ∈ F j) :
    τ g B A ≤ ∑ j, τ g (F j) A := by
  exact (swap_le _ hd.symm).trans ((Ring.Patch.split_one g A B F hs hc).trans
    (Finset.sum_le_sum fun j _ => swap_le _ (hd.mono_right (hs j))))

end

theorem split (hl : 1 ≤ l) (hr : l ≤ R) (hm : 64*R ≤ m) (N : ℕ) :
    score l m N ≤ ∑ j : Index,
      τ (freeGraph betaChi_pos.le (box N)) (piece R N j) (left l N) := by
  let g := freeGraph betaChi_pos.le (box N)
  have hd : Disjoint (left l N) (outside (64*R) N) :=
    Finset.disjoint_left.mpr fun i hi hj =>
      outside_iff.mp hj (Cut.box_subset (by omega : l ≤ 64*R-1) (mem_left.mp hi))
  have hb : belt R N ⊆ outside (64*R) N := by
    intro x hx
    obtain ⟨j,hj⟩ := mem_belt.mp hx
    exact far (hl.trans hr) N j hj
  refine (enlarge g (B := outside (64*R) N) ?_ hd).trans ?_
  · exact fun _ h => outside_iff.mpr (fun hh =>
      outside_iff.mp h (Cut.box_subset (by omega : 64*R-1 ≤ m-1) hh))
  refine (shrink g hb ?_ ?_).trans (sum g (hd.mono_right hb) (piece R N)
    (fun j _ h => mem_belt.mpr ⟨j,h⟩) (fun _ h => mem_belt.mp h))
  · intro e he he'
    have hy := not_not.mp (mt outside_iff.mpr he')
    have hu := (step_mem_box_succ hy e.val.2).2
    change target e.val - Pi.single e.val.2 1 ∈ box (64*R-1+1) at hu
    rw [target,add_sub_cancel_right] at hu
    exact cover (hl.trans hr) he (Cut.box_subset (by omega : 64*R-1+1 ≤ 65*R) hu)
  · intro e he he'
    have hy := not_not.mp (mt outside_iff.mpr he')
    exact cover (hl.trans hr) he (Cut.box_subset (by omega : 64*R-1+1 ≤ 65*R)
      (step_mem_box_succ hy e.val.2).1)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Response.Vector.Face
end
