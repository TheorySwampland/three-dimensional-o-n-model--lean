module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak.Exterior.Shield
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak.Exterior.Mirror
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak.Shift
public import ONModel3D.StatisticalMechanics.Stiffness.Shell.Result

/-! Move the double label to the origin, enlarge the arbitrary exterior set to a full shell, and remove all exterior loops. The new free volume can be made arbitrarily large. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak

open Critical NonGaussian.Bridge StatisticalMechanics.PhaseDiagram Arrival
open XY.Current (moveBond internalBonds mem_internal)
open Thermal.Ring (identify)
open Ring.Patch (oneRoot inclusion)
open StatisticalMechanics.Stiffness.Shell (norm_target)

namespace Exterior

variable {β : ℝ} {N K R M : ℕ}

def outside (K R M : ℕ) : Finset ↥(box M) :=
  Finset.univ.filter fun i => i.val ∉ box ((K-1)*R-1)

theorem outside_mem (i : ↥(box M)) :
    i ∈ outside K R M ↔ i.val ∉ box ((K-1)*R-1) := by simp [outside]

def rim (hM : K*R ≤ M) : Finset ↥(box M) :=
  (Ring.Face.outer K R).map (inclusion (Cut.box_subset hM))

theorem rim_mem (hM : K*R ≤ M) (i : ↥(box M)) :
    i ∈ rim hM ↔ i ∈ outside K R M ∧ i.val ∈ box (K*R) := by
  rw [rim,Finset.mem_map]
  constructor
  · rintro ⟨y,hy,rfl⟩
    exact ⟨(outside_mem _).mpr (Ring.Face.mem_outer.mp hy),y.property⟩
  · rintro ⟨h₁,h₂⟩
    exact ⟨⟨i.val,h₂⟩,Ring.Face.mem_outer.mpr ((outside_mem i).mp h₁),rfl⟩

private theorem edge_in (hK : 32 ≤ K) (hR : 1 ≤ R) (hM : K*R ≤ M) {i j : ↥(box M)}
    (h : ‖i.val‖ ≤ ‖j.val‖ + 1)
    (hi : i ∈ outside K R M) (hj : j ∉ outside K R M) :
    i ∈ rim hM := by
  have hk : (K-1)*R-1+1 ≤ K*R := by
    have h₁ := Nat.mul_le_mul_right R (show 1 ≤ K-1 by omega)
    have h₂ := Nat.mul_le_mul_right R (Nat.sub_le K 1)
    omega

  have hm : j.val ∈ box ((K-1)*R-1) := by simpa only [outside_mem,not_not] using hj
  refine (rim_mem hM i).mpr ⟨hi,mem_box_norm.mpr (h.trans ?_)⟩
  exact (add_le_add (mem_box_norm.mp hm) le_rfl).trans (by exact_mod_cast hk)

theorem rim_le (hb : 0 ≤ β) (hK : 32 ≤ K) (hR : 1 ≤ R) (hM : K*R ≤ M)
    (x v w : ↥(box M)) :
    let g := freeGraph hb (box M)
    four (identify g (oneRoot (outside K R M))) (some v) (some w) (some x) (some x) 1 ≤
      four (identify g (oneRoot (rim hM))) (some v) (some w) (some x) (some x) 1 := by
  intro g
  refine shrink g (fun i h => ((rim_mem hM i).mp h).1) ?_ ?_ x v w
  · intro e
    refine edge_in hK hR hM ?_
    change ‖e.val.1‖ ≤ ‖StatisticalMechanics.target e.val‖ + 1
    linarith only [(abs_le.mp (norm_target e.val)).1]
  · intro e
    refine edge_in hK hR hM ?_
    change ‖StatisticalMechanics.target e.val‖ ≤ ‖e.val.1‖ + 1
    linarith only [(abs_le.mp (norm_target e.val)).2]

theorem outside_miss (hK : 32 ≤ K) (hR : 1 ≤ R) {y : ↥(box M)} (hy : y.val ∈ box (2*R)) :
    y ∉ outside K R M := by
  have h := Nat.mul_lt_mul_of_pos_right (show 2 < K-1 by omega) hR
  exact fun h' => (outside_mem y).mp h' (Cut.box_subset (by omega : 2*R ≤ (K-1)*R-1) hy)

theorem transfer (hb : 0 ≤ β) (hK : 32 ≤ K) (hR : 1 ≤ R) (hM : K*R ≤ M) (hN : 2*N ≤ M)
    (S : Finset ↥(box N)) (x v w : ↥(box N))
    (hS : ∀ i ∈ S, (↑(K*R:ℕ):ℝ) ≤ ‖i.val-x.val‖)
    (x' v' w' : ↥(box M)) (hx : x'.val = 0)
    (hv : v'.val = v.val-x.val) (hw : w'.val = w.val-x.val)
    (hv' : v'.val ∈ box (2*R)) (hw' : w'.val ∈ box (2*R)) :
    four (identify (freeGraph hb (box N)) (oneRoot S)) (some v) (some w) (some x) (some x) 1 ≤
      four (identify (freeGraph hb (box M)) (oneRoot (rim hM))) (some v') (some w')
        (some x') (some x') 1 := by
  let d := -x.val
  have hd : ‖d‖ ≤ (N:ℝ) := (norm_neg x.val).trans_le (mem_box_norm.mp x.property)
  have hm (z : Site) (hz : z ∈ box N) : d + z ∈ box M := by
    apply Cut.box_subset hN
    rw [mem_box_norm]
    push_cast
    linarith only [hd,mem_box_norm.mp hz,norm_add_le d z]
  let ι : ↥(box N) ↪ ↥(box M) :=
    (Equiv.addLeft d).toEmbedding.subtypeMap (fun z hz => hm z hz)
  have he (e : LatticeBond) (h : e ∈ internalBonds (box N)) :
      moveBond d e ∈ internalBonds (box M) := by
    obtain ⟨hu,hv⟩ := mem_internal.mp h
    have ht : StatisticalMechanics.target (moveBond d e) = d + StatisticalMechanics.target e :=
      add_assoc _ _ _
    exact mem_internal.mpr ⟨hm _ hu,ht.symm ▸ hm _ hv⟩
  let κ : ↥(internalBonds (box N)) ↪ ↥(internalBonds (box M)) :=
    (moveBond d).toEmbedding.subtypeMap (fun e he' => he e he')
  have hι (i : ↥(box N)) : (ι i).val = i.val - x.val := by
    change -x.val + i.val = _
    abel
  have hr := Nat.mul_le_mul_right R hK
  have hs (i : ↥(box N)) (hi : i ∈ S) : ι i ∈ outside K R M := by
    rw [outside_mem,hι]
    intro he
    have h₁ := (hS i hi).trans (mem_box_norm.mp he)
    have h₂ := Nat.mul_le_mul_right R (Nat.sub_le K 1)
    have h₃ : K*R ≤ (K-1)*R-1 := Nat.cast_le.mp h₁
    omega
  have hx₀ : x'.val ∈ box (2*R) := by rw [hx,mem_box_norm,norm_zero]; positivity
  have hi : ι x = x' := Subtype.ext (by rw [hι,hx,sub_self])
  have hj : ι v = v' := Subtype.ext ((hι v).trans hv.symm)
  have hk : ι w = w' := Subtype.ext ((hι w).trans hw.symm)
  have hu (i : ↥(box N)) (ha : ι i ∉ outside K R M) : oneRoot S i = some i :=
    ite_eq_right fun h => ha (hs i h)
  have hx' := outside_miss hK hR hx₀
  have hv'' := outside_miss hK hR hv'
  have hw'' := outside_miss hK hR hw'
  have ht := enlarge (freeGraph hb (box N)) (freeGraph hb (box M)) ι κ (fun _ => rfl)
    (fun _ => Subtype.ext (add_assoc _ _ _)) (fun _ => le_rfl) hs x v w
  rw [hu v (by rwa [hj]),hu w (by rwa [hk]),hu x (by rwa [hi]),hi,hj,hk] at ht
  have h₁ : oneRoot (outside K R M) x' = some x' := ite_eq_right hx'
  have h₂ : oneRoot (outside K R M) v' = some v' := ite_eq_right hv''
  have h₃ : oneRoot (outside K R M) w' = some w' := ite_eq_right hw''
  rw [h₁,h₂,h₃] at ht
  exact ht.trans (rim_le hb hK hR hM x' v' w')

end Exterior
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak
