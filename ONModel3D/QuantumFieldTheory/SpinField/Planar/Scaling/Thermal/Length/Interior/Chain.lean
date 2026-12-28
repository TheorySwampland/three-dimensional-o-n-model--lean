module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Interior.Short
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Interior.Window

/-! Chaining uses a fixed remaining graph. Intermediate windows are
entirely inside the target, so iteration does not erode its boundary. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Interior

open Arrival Critical NonGaussian.Bridge StatisticalMechanics.PhaseDiagram
open Critical.Drop (axial)
open NonGaussian (betaChi)

variable {β A K : ℝ} {s t N : ℕ} {x y z : Site} {q : ↥(box N) → ℝ}

def fraction (K : ℝ) (n : ℕ) : ℝ := (1/2) / (64*K^2)^n

theorem fraction_pos (hK : 0 < K) (n : ℕ) : 0 < fraction K n := by
  unfold fraction
  positivity

theorem chain (hb : β ∈ Set.Ioc 0 betaChi) (hq : Linear.Clear q z (11*t))
    (ht : s ≤ t) (hA : 0 < A) (hK : 0 < K) (hm : X β (2*s) / (box s).card ≤ K*A)
    (hl : ∀ x ∈ box (3*t), ∀ y ∈ box (3*t), y-x ∈ box (3*s) → A/2 ≤
      response (freeGraph hb.1.le (box N)) q (place N z x) (place N z y))
    (n : ℕ) (hx : x ∈ box (3*t)) (hy : y ∈ box (3*t)) (hxy : y-x ∈ box ((n+3)*s)) :
    fraction K n * A ≤
      response (freeGraph hb.1.le (box N)) q (place N z x) (place N z y) := by
  induction n generalizing y with
  | zero =>
    rw [fraction,pow_zero,div_one,one_div,inv_mul_eq_div]
    exact hl _ hx _ hy hxy
  | succ n ih =>
    have hn : s ≤ (n+2)*s := Nat.le_mul_of_pos_left _ (by omega)
    rw [show (n+1+3)*s = (n+2)*s + 2*s by ring] at hxy
    obtain ⟨u,hu⟩ := middle ht hn hx hy hxy
    let F := fun w => place N z (u+w)
    have hroom (w : Site) (hw : w ∈ box s) : u+w ∈ box (11*t) :=
      Cut.box_subset (by omega) (hu w hw).1
    have hf (w : Site) (hw : w ∈ box s) : (F w).val = z+u+w := by
      rw [show F w = place N z (u+w) by rfl,place_eq hq.room _ (hroom w hw),add_assoc]
    have hi : Set.InjOn F (box s) := by
      intro a ha b hb' he
      have h := congrArg Subtype.val he
      rw [hf _ ha,hf _ hb'] at h
      exact add_left_cancel h
    have hc (w : Site) (hw : w ∈ box s) : q (F w) = 1 := by
      refine hq.intact _ ?_
      rw [cube,hf _ hw,add_assoc,add_sub_cancel_left]
      exact hroom w hw
    rw [show fraction K (n+1) = fraction K n / (64*K^2) by
      rw [fraction,fraction,pow_succ,← div_div _ ((64*K^2)^n)]]
    refine join _ hA (fraction_pos hK n) hK (positive hb _) hi hc ?_ ?_ hm ?_ ?_
    · intro a ha b hb'
      apply hl _ (hu a ha).1 _ (hu b hb').1
      rw [add_sub_add_left_eq_sub]
      exact Cut.box_subset (show 2*s ≤ 3*s by omega) (sub_mem_double_box hb' ha)
    · intro a ha
      refine le_trans (Finset.sum_congr rfl fun b _ => response_comm _ q (F b) (F a)).le ?_
      exact row_bound hb hq.upper hf _ ha
    · intro w hw
      refine ih (hu w hw).1 ?_
      rw [show (n+3)*s = (n+2)*s+s by ring]
      exact (hu w hw).2.1
    · intro w hw
      exact hl _ hy _ (hu w hw).1 (hu w hw).2.2

theorem long (hb : β ∈ Set.Ioc 0 betaChi) (hq : Linear.Clear q z (11*t))
    (ht : 6*s ≤ t) (hd : 24 * axial (XY.freeState β) t ≤ axial (XY.freeState β) (9*s))
    (hK : 0 < K) (hm : X β (2*s) / (box s).card ≤ K * axial (XY.freeState β) (9*s))
    {B : ℕ} (hB : t ≤ B*s) (hx : x ∈ box (3*t)) (hy : y ∈ box (3*t)) :
    fraction K (6*B) * axial (XY.freeState β) (9*s) ≤
      response (freeGraph hb.1.le (box N)) q (place N z x) (place N z y) := by
  refine chain hb hq (by omega) (free_axial_pos hb.1 _) hK hm
    (fun _ hx' _ hy' => short hb hq ht hd hx' hy') _ hx hy ?_
  refine Cut.box_subset ?_ (sub_mem_double_box hy hx)
  rw [Nat.add_mul,Nat.mul_assoc]
  omega

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Interior
