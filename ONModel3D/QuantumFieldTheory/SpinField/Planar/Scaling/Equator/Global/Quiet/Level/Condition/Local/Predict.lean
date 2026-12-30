module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Condition.Local.Arm
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Condition.Local.Wall
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Prediction.Lattice
import Mathlib.Tactic.Linarith

/-! The local sixteenth moment of a posterior spin in a weak positive
field. The walls of all smaller cubes carry the field, and their means
stay below the common envelope, so the recursion over the reports is
the one without field. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Condition

open MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram Finset
open StatisticalMechanics.LayerBridge.Capacity (splice)
open NonGaussian (betaChi boxSum)
open NonGaussian.Threshold (betaChi_pos)
open NonGaussian.Bridge NonGaussian.Bridge.Prediction
open Thermal.Dose (arm)
open Equator.Window.Prediction (Profile Profile.tolerance Profile.precision frame gap gap_le gap_self
  gap_triangle move_inside price price_nonneg moment table_eq)
open Equator.Window.Bridge (Channel hidden)

variable {μ : ProbabilityMeasure (SpinConfiguration 2)} {Λ : Finset Site} {C ν m : ℝ}
    {G : ℕ → ℝ} {R : ℕ} {x : ↥Λ} {ι : Type} [Fintype ι] {A : Channel ↥Λ ι}

private theorem individual (h : Profile G C ν)
    (hs : ∀ i : ↥Λ, ∑ k ∈ univ.filter (fun k => A.atSite k = i), A.amp k ^ 2 ≤
      Profile.precision G C ν R) (k : ι) {r : ℕ} (hr : r ≤ R) :
    A.amp k ≤ 1 ∧ A.amp k ≤ G r := by
  have hh : A.amp k^2 ≤ Profile.precision G C ν R :=
    (single_le_sum (s := univ.filter (fun j => A.atSite j = A.atSite k))
      (f := fun j => A.amp j ^ 2) (fun _ _ => sq_nonneg _)
      (mem_filter.mpr ⟨mem_univ k, rfl⟩)).trans (hs (A.atSite k))
  exact ⟨(le_abs_self _).trans (abs_le_one_iff_mul_self_le_one.mpr
      ((sq _).symm.le.trans (hh.trans (h.precision_le_one R)))),
    (le_abs_self _).trans (le_of_sq_le_sq (by rw [sq_abs]; exact hh.trans (h.precision_cap hr)) (h.pos _).le)⟩

private theorem collect (h : Profile G C ν)
    (hs : ∀ i : ↥Λ, ∑ k ∈ univ.filter (fun k => A.atSite k = i), A.amp k ^ 2 ≤
      Profile.precision G C ν R) (z : Site) :
    ∑ k ∈ univ.filter (fun k => (A.atSite k).val = z), A.amp k^2 ≤ Profile.precision G C ν R := by
  by_cases hz : z ∈ Λ
  · simpa only [Subtype.ext_iff] using hs ⟨z,hz⟩
  have he : ∀ k, (A.atSite k).val ≠ z := fun k h => hz (h ▸ (A.atSite k).property)
  simpa [he] using (h.precision_pos R).le

private theorem edge_gap (e : LatticeBond) : gap e.1 (target e) ≤ 1 ∧ gap (target e) e.1 ≤ 1 := by
  have h : dist (target e) e.1 ≤ 1 := by
    rw [dist_pi_le_iff zero_le_one]
    intro i
    simp only [target,Pi.add_apply,Pi.single_apply,Int.dist_eq]
    split <;> simp
  constructor
  · rw [← Nat.cast_le (α := ℝ),Equator.Window.Prediction.gap_cast]
    simpa using h
  · rw [← Nat.cast_le (α := ℝ),Equator.Window.Prediction.gap_cast,dist_comm]
    simpa using h

/-- The walls inside a cube with a weak field. -/
theorem ghost_wall (hμ : IsFreeBoundaryState betaChi μ) (o : ↥Λ) {h : ↥Λ → ℝ} (hh : 0 ≤ h)
    (A : Channel ↥Λ ι) {D : Finset ↥Λ} (ho : o ∈ D) (ξ : Pattern 2 Λ) {y : ↥Λ} {t : ℕ}
    (hG : arm betaChi (box t) 0 + m/2 * boxSum μ t ≤ G t)
    (hn : move y.val (box (t+1)) ⊆ Λ) (hD : ∀ z ∈ D, z.val ∉ move y.val (box t))
    (hm : ∀ z : ↥Λ, z.val ∈ move y.val (box t) → h z ≤ m) :
    (frame A D ξ).Wall (hidden (ghost betaChi_pos.le o hh) D ξ).toMeasure G y t := by
  let U := observedSites Λ (move y.val (box t))
  have hu (z : ↥Λ) : z ∈ U ↔ gap y.val z.val ≤ t := by
    rw [mem_observedSites,← gap_le]
  refine wall _ A ξ (U := U) (fun z hz hd => hD z hd ((mem_observedSites ..).mp hz))
    (fun z hz => (hu z).mp hz) ?_ fun ζ c =>
      (field_wall (G := fun _ => arm betaChi (box t) 0) hμ le_rfl hn o (hD o ho) hh hm ζ c).trans hG
  intro e
  right
  cases e with
  | inl e =>
    let a := (freeGraph betaChi_pos.le Λ).left e
    let b := (freeGraph betaChi_pos.le Λ).right e
    have he : gap a.val b.val ≤ 1 ∧ gap b.val a.val ≤ 1 := edge_gap e.val
    change (a ∉ U ∧ b ∉ U) ∨ (a ∈ D ∨ gap y.val a.val ≤ t+1) ∧ (b ∈ D ∨ gap y.val b.val ≤ t+1)
    by_cases ha : a ∈ U
    · have h₁ := (hu a).mp ha
      exact .inr ⟨.inr (h₁.trans (Nat.le_succ _)),.inr ((gap_triangle _ a.val _).trans
        (add_le_add h₁ he.1))⟩
    by_cases hb : b ∈ U
    · have h₁ := (hu b).mp hb
      exact .inr ⟨.inr ((gap_triangle _ b.val _).trans (add_le_add h₁ he.2)),
        .inr (h₁.trans (Nat.le_succ _))⟩
    exact .inl ⟨ha,hb⟩
  | inr i =>
    change (i ∉ U ∧ o ∉ U) ∨ (i ∈ D ∨ gap y.val i.val ≤ t+1) ∧ (o ∈ D ∨ gap y.val o.val ≤ t+1)
    by_cases hi : i ∈ U
    · exact .inr ⟨.inr (((hu i).mp hi).trans (Nat.le_succ _)),.inl ho⟩
    · exact .inl ⟨hi,fun h => hD o ho ((mem_observedSites ..).mp h)⟩

/-- One direction of one spin, for arbitrary spins outside the cube and
an arbitrary field there. -/
theorem field_single (hμ : IsFreeBoundaryState betaChi μ) (h : Profile G C ν)
    (ha : ∀ t ≤ R, arm betaChi (box t) 0 + m/2 * boxSum μ t ≤ G t)
    (o : ↥Λ) {f : ↥Λ → ℝ} (hf : 0 ≤ f)
    (A : Channel ↥Λ ι) {D : Finset ↥Λ} (ho : o ∈ D) (ξ : Pattern 2 Λ)
    (hn : move x.val (box (R+1)) ⊆ Λ) (hD : ∀ y ∈ D, y.val ∉ move x.val (box R))
    (hm : ∀ z : ↥Λ, z.val ∈ move x.val (box R) → f z ≤ m)
    (hA : ∀ k, 0 ≤ A.amp k)
    (hs : ∀ i : ↥Λ, ∑ k ∈ univ.filter (fun k => A.atSite k = i), A.amp k ^ 2 ≤
      Profile.precision G C ν R) (i : Fin 2) :
    moment (hidden (ghost betaChi_pos.le o hf) D ξ).toMeasure (A.input D ξ)
      (fun η => coord i x (splice D η ξ)) 16 ≤ (4*C * G R)^16 := by
  have hb : (frame A D ξ).Budget (hidden (ghost betaChi_pos.le o hf) D ξ).toMeasure G (4*C) x R :=
    { one := by linarith only [h.one]
      initial := h.initial
      pos := fun t _ => h.pos t
      bound := fun t _ => h.half t
      wall := by
        intro y t ht
        change gap x.val y.val + t ≤ R at ht
        exact ghost_wall hμ o hf A ho ξ (ha t (by omega))
          ((move_inside (by omega : gap x.val y.val + (t+1) ≤ R+1)).trans hn)
          (fun z hz h' => hD z hz (move_inside ht h')) fun z hz => hm z (move_inside ht hz)
      amp := by
        intro y t ht k hk
        have hh := individual h hs k (r := (frame A D ξ).d y ((frame A D ξ).site k)/4)
          (by omega)
        exact ⟨hA k,hh⟩
      charge := by
        intro y t ht
        have he := h.charge (h.precision_pos R).le (collect h hs) y.val t
        exact (mul_le_mul_of_nonneg_left he (add_nonneg zero_le_one price_nonneg)).trans
          (h.spent (by omega : t ≤ R)) }
  have he := hb.single univ i
  rw [table_eq] at he
  exact he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Condition
end
