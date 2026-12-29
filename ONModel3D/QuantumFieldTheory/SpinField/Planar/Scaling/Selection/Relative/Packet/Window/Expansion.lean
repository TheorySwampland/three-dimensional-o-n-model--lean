module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Restart.Layer.Equivariance
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Terminal.Entry
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Band.Tree.Iteration
import Mathlib.Tactic.Positivity

/-! Move every translation to the fine input before applying the iterated
posterior. All translated tables fit in one enlarged cube. Their supremum
price involves only the volume of the block at each step. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Window

open Reference Meet Meet.Reading Meet.Reading.Orbit Meet.Restart.Layer
open Recovery.Layer.Band
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open scoped Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {q : Letters A} {m : ℕ} {K : Channel (width m) A} (hk : K.push q = q)
    (hh : Homogeneous q)

open StatisticalMechanics LocalTest

private theorem inside {k n r : ℕ} {x : Site} (hx : x ∈ box k) (h : k + n ≤ r) :
    move x (box n) ⊆ box r := by
  intro y hy
  obtain ⟨z,hz,rfl⟩ := Finset.mem_map.mp hy
  change x + z ∈ box r
  rw [Critical.mem_box_norm]
  exact (norm_add_le _ _).trans ((add_le_add (Critical.mem_box_norm.mp hx)
    (Critical.mem_box_norm.mp hz)).trans (by exact_mod_cast h))

omit [Nonempty A] in
private theorem gather (q : Letters A) (r : ℕ) (f : Site → Hilbert q)
    {B : ℝ} (h : ∀ u ∈ box m, ∃ d : (↥(box r) → A) → ℝ,
      f u = (Hilbert.tests q).expand (box r) d ∧ ∀ y, |d y| ≤ B) :
    ∃ a : (↥(box r) → A) → ℝ, (∑ u ∈ box m, f u) = (Hilbert.tests q).expand (box r) a ∧
      ∀ y, |a y| ≤ (width m:ℝ)^3 * B := by
  choose d hd hb using fun u : ↥(box m) => h u u.property
  refine ⟨fun y => ∑ u, d u y,?_,?_⟩
  · rw [← Finset.sum_attach,Finset.attach_eq_univ]
    simp_rw [hd,Tests.expand,Finset.sum_smul]
    exact Finset.sum_comm
  intro y
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum
    (fun u _ => hb u y)).trans_eq ?_)
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_coe,
    PhaseDiagram.Pressure.box_card,nsmul_eq_mul,Nat.cast_pow]
  rfl

include hk in
private theorem move_posterior (t : ℕ) (u : Site) (x : Hilbert q) :
    Restart.Layer.translate hh u ((Orbit.step hk ^ (t+1)) x) =
      (Orbit.step hk ^ (t+1)) (Restart.Layer.translate hh (width (Tree.extent m t) • u) x) := by
  induction t generalizing u with
  | zero => rw [pow_one,Tree.extent,translate_step hk hh]
  | succ t ih =>
    rw [pow_succ',mul_apply_eq_comp,mul_apply_eq_comp,← translate_step hk hh,
      ih,Tree.extent,Tree.width_combine,mul_smul]

variable {hk} (e : Estimates hk)

theorem expanded (t n : ℕ) (x : regular hk)
    {B : ℝ} (a : (↥(box n) → A) → ℝ) (hx : x.val = (Hilbert.tests q).expand (box n) a)
    (hb : ∀ y, |a y| ≤ B) :
    ∃ d : (↥(box (n + Tree.extent m t)) → A) → ℝ,
      ((advance hh e ^ (t+1)) x).val =
        (Orbit.step hk ^ (t+1)) ((Hilbert.tests q).expand (box (n + Tree.extent m t)) d) ∧
      ∀ y, |d y| ≤ ((width m:ℝ)^3)^(t+1) * B := by
  induction t with
  | zero =>
    rw [Tree.extent]
    obtain ⟨d,hd,hu⟩ := gather (m := m) q (n+m) (fun u => Restart.Layer.translate hh u x.val)
      (B := B) (fun u h => by
        have hs := inside h (show m+n ≤ n+m by omega)
        rw [hx,translate_expand,(Hilbert.tests q).expand_refine hs]
        exact ⟨_,rfl,fun _ => hb _⟩)
    refine ⟨d,?_,by simpa only [Nat.zero_add,pow_one] using hu⟩
    rw [pow_one,pow_one,advance_apply,← map_sum,hd]
  | succ t ih =>
    rw [Tree.extent]
    obtain ⟨d,hd,hu⟩ := ih
    let r := Tree.extent m t
    let f := (Hilbert.tests q).expand (box (n+r)) d
    obtain ⟨g,hg,hv⟩ := gather (m := m) q (n + Tree.combine m r)
      (fun u => Restart.Layer.translate hh (width r • u) f) (B := ((width m:ℝ)^3)^(t+1) * B)
      (fun u h => by
        have hu' : width r • u ∈ box (m * width r) := by
          rw [Critical.mem_box_norm]
          refine norm_nsmul_le.trans ?_
          rw [Nat.cast_mul,mul_comm (m:ℝ)]
          exact mul_le_mul_of_nonneg_left (Critical.mem_box_norm.mp h) (Nat.cast_nonneg _)
        have hs := inside hu' (show m * width r + (n+r) ≤ n + Tree.combine m r by
          unfold Tree.combine
          omega)
        unfold f
        rw [translate_expand,(Hilbert.tests q).expand_refine hs]
        exact ⟨_,rfl,fun _ => hu _⟩)
    refine ⟨g,?_,by rw [pow_succ' _ (t+1),mul_assoc]; exact hv⟩
    rw [pow_succ',mul_apply_eq_comp,advance_apply,hd,← map_sum]
    simp_rw [move_posterior hk hh]
    rw [← map_sum,pow_succ' _ (t+1),mul_apply_eq_comp,← hg]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Window
end
