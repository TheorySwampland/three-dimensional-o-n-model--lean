module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Probe.Map
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Projection.Unit
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Ring.Passage.Exchange
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Cloud.Sample

/-! A one-sided estimate at fixed endpoint sites survives the three
probability averages. For the projected field each positive channel
costs at most twice the size of its coefficient vector. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Probe

open Filter
open Cloud (Stage cluster cluster_le spot smooth_spot legs)
open Collision.Ring (Stack)
open Collision.Projection (Reading fold full field positive)
open Collision.Evolution (draw combine size)
open Replica.Free (Dose Legs)
open Pole (remote tip)

private theorem fold_le {x : Dose} (hx : Cloud.Prob x) {n : ℕ} {F : Legs → ℝ} {C : ℝ}
    (he : ∀ p : Legs, p.length = n → (∀ l ∈ p, l.2 ∈ x.support) → F p ≤ C) :
    fold x n F ≤ C :=
  (Projection.fold_mono hx (G := fun _ => C) he).trans_eq (Projection.fold_const hx n C)

private theorem draw_le {x : Dose} (hx : Cloud.Prob x) {i j : ℕ} {F : Legs → ℝ} {C : ℝ}
    (he : ∀ p : Legs, p.length = i+j → (∀ l ∈ p, l.2 ∈ x.support) → F p ≤ C) :
    draw x i j F ≤ C := by
  have hp (m : ℕ) : Cloud.Probability (List.replicate m x) := by
    intro w hw
    rwa [List.eq_of_mem_replicate hw]
  have hs {m : ℕ} {p : List Site} (h : Cloud.Picks (List.replicate m x) p) (b : Bool) :
      ∀ l ∈ legs b p, l.2 ∈ x.support := by
    intro l hl
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hl
    obtain ⟨v,hv,hm⟩ := h.mem hj
    rwa [List.eq_of_mem_replicate hv] at hm
  refine Cloud.sample_le_of_forall (hp i) fun p h₁ =>
    Cloud.sample_le_of_forall (hp j) fun q h₂ =>
      he _ ?_ (List.forall_mem_append.mpr ⟨hs h₁ true, hs h₂ false⟩)
  simp only [legs, List.length_append, List.length_map, h₁.length_eq, h₂.length_eq,
    List.length_replicate]

private theorem combine_le {e : Bool} {k : ℕ} {v : ℝ × ℝ} {F : ℕ → ℕ → ℝ} {C M : ℝ}
    (hv : positive v) (hm : size v ≤ M) (hc : 0 ≤ C)
    (he : ∀ i j, i+j = 2*k+2 → F i j ≤ C) : combine e k v F ≤ 2*M*C := by
  have hw : 0 ≤ Evolution.weight e ∧ Evolution.weight e ≤ 2 := by
    cases e <;> norm_num [Evolution.weight]
  rw [size, abs_of_nonneg hv.1, abs_of_nonneg hv.2] at hm
  calc
    combine e k v F ≤ v.1 * (C+C) + 2 * v.2 * C :=
      add_le_add (mul_le_mul_of_nonneg_left
        (add_le_add (he _ _ (by omega)) (he _ _ (by omega))) hv.1)
        ((mul_le_mul_of_nonneg_left (he _ _ (by omega)) (mul_nonneg hw.1 hv.2)).trans
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hw.2 hv.2) hc))
    _ = 2 * (v.1 + v.2) * C := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm zero_le_two) hc

theorem endpoint (k : ℕ) (R : ℝ) (W : Peak.Windows) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ a in (cluster : Filter Stage), ∀ i j l : Legs,
      i.length = 2 → (∀ b ∈ i, b.2 ∈ (spot 0 a).support) →
      j.length = 2*k+2 → (∀ b ∈ j, b.2 ∈ (spot tip a).support) →
      l.length = 2*(k+2) → (∀ b ∈ l, b.2 ∈ (spot (remote R) a).support) →
      Ends W R c a.2 k (i ++ j) l := by
  filter_upwards [((smooth_spot 0).mono cluster_le).located c hc,
    ((smooth_spot tip).mono cluster_le).located c hc,
    ((smooth_spot (remote R)).mono cluster_le).located _ W.pos]
    with a hx hy hu i j l hi hI hj hJ hl hL
  refine ⟨?_, fun b hb => (hu _ (hL b hb)).le, ?_, hl⟩
  · intro b hb
    rcases List.mem_append.mp hb with h | h
    · exact ⟨false,(hx _ (hI b h)).le⟩
    · exact ⟨true,(hy _ (hJ b h)).le⟩
  · rw [List.length_append, hi, hj]
    omega

variable (ν : State) (z : UnitFn) (S : Stack) (k : ℕ) (R : ℝ) (W : Peak.Windows)
    {c : ℝ} (hc : 0 < c)

private theorem prepend (n : ℕ) (P N U V : Legs) :
    S.read ν z n (P ++ U) (V ++ N) = extra ν z S n P N U V :=
  Ring.scaled_perm ν z n (S.field z n) Finset.univ List.perm_append_comm (List.Perm.refl _)

theorem map_full (a : Stage) (L : Reading →ₗ[ℝ] ℝ) :
    L (full ν z S k R a) =
      Projection.applyWord (spot 0 a) (spot tip a) (spot (remote R) a) k
        (fun i j l => L (extra ν z S a.2 (i ++ j) l)) := by
  unfold full
  simp only [prepend, map_applyWord]

theorem map_field (v w : ℝ × ℝ) (a : Stage) (L : Reading →ₗ[ℝ] ℝ) :
    L (field ν z S k R v w a) =
      fold (spot (remote R) a) (2*(k+2)) (fun l => Coupled.product k v w (fun i j r s =>
        draw (spot 0 a) i j (fun p => draw (spot tip a) r s
          (fun q => L (extra ν z S a.2 (p ++ q) l))))) := by
  unfold field
  simp only [Coupled.pair, Coupled.raw, prepend, map_fold, map_product, map_draw]

include hc

theorem lift_full :
    ∀ᶠ a in (cluster : Filter Stage), ∀ (L : Reading →ₗ[ℝ] ℝ) (C : ℝ),
      (∀ P N : Legs, Ends W R c a.2 k P N → L (extra ν z S a.2 P N) ≤ C) →
      L (full ν z S k R a) ≤ C := by
  filter_upwards [endpoint k R W hc] with a ha L C he
  rw [map_full, Projection.applyWord]
  exact fold_le (Cloud.cube_prob ..) fun l hl hL =>
    fold_le (Cloud.cube_prob ..) fun i hi hI =>
      fold_le (Cloud.cube_prob ..) fun j hj hJ =>
        he _ _ (ha i j l hi hI hj hJ hl hL)

theorem lift_field {M : ℝ} (v w : ℝ × ℝ) (hv : positive v) (hw : positive w)
    (hv' : size v ≤ M) (hw' : size w ≤ M) :
    ∀ᶠ a in (cluster : Filter Stage), ∀ (L : Reading →ₗ[ℝ] ℝ) (C : ℝ), 0 ≤ C →
      (∀ P N : Legs, Ends W R c a.2 k P N → L (extra ν z S a.2 P N) ≤ C) →
      L (field ν z S k R v w a) ≤ 2*M*(2*M*C) := by
  have hM : 0 ≤ M := (add_nonneg (abs_nonneg _) (abs_nonneg _)).trans hv'
  filter_upwards [endpoint k R W hc] with a ha L C hC he
  rw [map_field]
  refine fold_le (Cloud.cube_prob ..) fun l hl hL => ?_
  unfold Coupled.product
  refine combine_le hv hv' (by positivity) fun i j hij =>
    combine_le hw hw' hC fun r s hrs =>
      draw_le (Cloud.cube_prob ..) fun p hp hP =>
        draw_le (Cloud.cube_prob ..) fun q hq hQ => ?_
  exact he _ _ (ha p q l (hp.trans hij) hP (hq.trans hrs) hQ hl hL)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Probe
