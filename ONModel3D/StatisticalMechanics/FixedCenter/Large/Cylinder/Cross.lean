module

public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Cylinder.Strong
public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Cylinder.Interval
public import ONModel3D.StatisticalMechanics.Prism.Cross
import Mathlib.Tactic.Linarith

/-! The end cross ratio of the ordinary free column for every extension
length, ising-ii/center.md, lines 20–60, and center-plane/tilt-cost.md,
lines 78–115 -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Cylinder

open MeasureTheory Filter LeeYang PhaseDiagram
open LayerChain (face)
open LayerBridge.Capacity (exchange indicator pressure lock potential pressure_eq_log ratio_rectangle)

variable {N : ℕ+} {i j : Fin N} {k : Fin 3} {L : ℕ}


private theorem sum_side (f : Bond k L → Plate k L)
    (hf : Function.Injective fun e : Bond k L =>
      (f e, if e.val.2 = axis k 0 then (0 : Fin 2) else 1)) {d : Plate k L → ℝ}
    (hd : ∀ b, 0 ≤ d b) : ∑ e, d (f e) ≤ 2 * ∑ b, d b := by
  classical
  let F (e : Bond k L) := (f e, if e.val.2 = axis k 0 then (0 : Fin 2) else 1)
  have h1 : ∑ e, d (f e) = ∑ x ∈ Finset.univ.map ⟨F, hf⟩, d x.1 := by
    rw [Finset.sum_map]
    rfl
  rw [h1]
  refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
    fun x _ _ => hd x.1).trans_eq ?_
  rw [Fintype.sum_prod_type]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat,
    Finset.mul_sum]

private theorem dir_eq {e f : Bond k L} (h : (if e.val.2 = axis k 0 then (0 : Fin 2) else 1) =
    if f.val.2 = axis k 0 then 0 else 1) : e.val.2 = f.val.2 := by
  rcases axis_cases k e.val.2 (bond_dir_ne e) with h3 | h3 <;>
    rcases axis_cases k f.val.2 (bond_dir_ne f) with h4 | h4 <;>
      simp [h3, h4, (axis_injective k).symm] at h ⊢

/-- Every site of the face lies on at most four of its bonds. -/
theorem face_degree (d : Plate k L → ℝ) (hd : ∀ b, 0 ≤ d b) :
    ∑ e : Bond k L, (d (left e) + d (right e)) ≤ 4 * ∑ b, d b := by
  rw [Finset.sum_add_distrib]
  have h1 := sum_side (k := k) (L := L) left (fun e f h => Subtype.ext (Prod.ext
    (congrArg (fun z => z.1.val) h) (dir_eq (congrArg Prod.snd h)))) hd
  have h2 := sum_side (k := k) (L := L) right (fun e f h => by
    have h3 := dir_eq (congrArg Prod.snd h)
    have h4 : e.val.1 + Pi.single e.val.2 1 = f.val.1 + Pi.single f.val.2 1 :=
      congrArg (fun z => z.1.val) h
    rw [h3] at h4
    exact Subtype.ext (Prod.ext (add_right_cancel h4) h3)) hd
  linarith only [h1, h2]

private theorem pressure_interval {β : ℝ} (hβ : 0 ≤ β) (i : Fin N) (h p r : ℕ) (hp : p ≤ r)
    (hr : r ≤ h) : Real.log (partition (exchange (N := N) (source (left (k := k) (L := L)) h)
      (sink right h) (active h β p r))) = (Prism.spin N (face k L) hβ).pressure (r - p) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hp
  obtain ⟨q, hq⟩ := Nat.exists_eq_add_of_le hr
  rw [add_assoc] at hq
  subst hq
  rw [partition_interval hβ i, Nat.add_sub_cancel_left]
  rfl

/-- The cross ratio is bounded uniformly in the length of the two extensions. -/
theorem cross_le (hq : QuadraticLower N i j) (hij : i ≠ j) {β : ℝ} (hβ : 0 ≤ β) {a : ℝ}
    (h0 : 0 < a) (ha : a ≤ 1) (k : Fin 3) (hL : 2 ≤ L) {M : ℕ} [NeZero M] (hM : 2 * L + 1 ∣ M)
    {g : ℝ} (hg0 : 0 ≤ g) (hg : ∀ᶠ n : ℕ in atTop, prismGain β i j (n + 1) M a ≤ g) (m : ℕ)
    {l H : ℝ} (hl : 0 < l) (hH : l ≤ H) :
    Prism.cross (Prism.spin N (face k L) hβ).pressure L m ≤
      4 * (2 * (26 * β * (2 * L + 1)^2 + L * ((2 * L + 1)^2 * (a^2 / 2 * g) +
        β * (2 * (2 * L + 1)))) / (L * a)^2 * (Real.log H - Real.log l)^2 +
          (2 * L + 1)^2 * (l + l)) +
        3 * (4 * (6 * β * (2 * L + 1)^2 * (Real.exp (2 * (6 * β)) * lock i H))) := by
  obtain ⟨n, rfl⟩ : ∃ n, L = n + 2 := ⟨L - 2, by omega⟩
  let n' := n + 2
  let h := m + (n' + m)
  let u := left (k := k) (L := n')
  let v := right (k := k) (L := n')
  let J := active (B := Plate k n') (E := Bond k n') h β m (m + n')
  let X := leftPart (B := Plate k n') (E := Bond k n') h β m n'
  let Y := rightPart (B := Plate k n') (E := Bond k n') h β m n'
  let S := indicator (layer (Plate k n') h m)
  let T := indicator (layer (Plate k n') h (m + n'))
  let P (W : (Fin (h + 1) × Bond k n') ⊕ (Fin h × Plate k n') → ℝ) (t s : ℝ) : ℝ :=
    pressure (N := N) (source u h) (sink v h) (J + W) i S T 0 t s
  have hh : m + n' ≤ h := by unfold h; omega
  have hcard : (Fintype.card (Plate k n') : ℝ) = (2 * (n' : ℝ) + 1)^2 := by
    exact_mod_cast card_plate k n'
  let c := 26 * β * (2 * (n' : ℝ) + 1)^2 + n' * ((2 * (n' : ℝ) + 1)^2 * (a^2 / 2 * g) +
    β * (2 * (2 * (n' : ℝ) + 1)))
  let A := 2 * c / (n' * a)^2 * (Real.log H - Real.log l)^2 + (2 * (n' : ℝ) + 1)^2 * (l + l)
  let D := 4 * (6 * β * (2 * (n' : ℝ) + 1)^2 * (Real.exp (2 * (6 * β)) * lock i H))
  have hX : J + X = active h β 0 (m + n') := add_sub_cancel _ _
  have hY : J + Y = active h β m h := add_sub_cancel _ _
  have hsquare (p r : ℕ) (W) (hW : J + W = active h β p r) (hp : p ≤ m) (hr : m + n' ≤ r) :
      |P W 0 0 + P W H H - P W l H - P W H l| ≤ A := by
    have hs := pressure_le (N := N) (u := u) (v := v) (p := p) (r := r) (m := m) (n := n') (h := h)
      hq hij hβ h0 (Nat.succ_pos _) hh (c := c)
      (fun t s _ _ => gain_face hij hβ h0 ha k n' hM hg0 hg (q := m) hp hr t s) hl hH
    rw [hcard] at hs
    simp only [P, hW]
    exact hs
  have hfield (f : Fin (h + 1) × Plate k n' → ℝ) (l' : ℕ) (h1 : m ≤ l') (h2 : l' ≤ m + n')
      (hf : ∀ x ∈ layer (Plate k n') h l', f x = H) :
      |LayerBridge.Capacity.ratio (fun W => Real.log (partition (potential (N := N) (source u h)
        (sink v h) (J + W) i f 0))) X Y| ≤ D := by
    have hs := strong_le (N := N) (u := u) (v := v) hβ face_degree i hh h1 h2 hf
    rw [hcard] at hs
    exact hs
  have hleft (s : ℝ) : |LayerBridge.Capacity.ratio (fun W => P W H s) X Y| ≤ D := by
    simp only [P, pressure_eq_log]
    refine hfield _ m le_rfl (by omega) fun x hx => ?_
    have h1 : x ∉ layer (Plate k n') h (m + n') := by
      rw [mem_layer] at hx ⊢
      omega
    simp [S, T, indicator, hx, h1]
  have hright (t : ℝ) : |LayerBridge.Capacity.ratio (fun W => P W t H) X Y| ≤ D := by
    simp only [P, pressure_eq_log]
    refine hfield _ (m + n') (by omega) le_rfl fun x hx => ?_
    have h1 : x ∉ layer (Plate k n') h m := by
      rw [mem_layer] at hx ⊢
      omega
    simp [S, T, indicator, hx, h1]
  have hmain := ratio_rectangle (P := P) (X := X) (Y := Y)
    (hsquare m (m + n') 0 (add_zero _) le_rfl le_rfl)
    (hsquare 0 h _ (active_split h β m n') (Nat.zero_le _) hh)
    (hsquare 0 (m + n') _ hX (Nat.zero_le _) le_rfl) (hsquare m h _ hY le_rfl hh)
    (hleft H) (hright l) (hleft l)
  have hP (p r : ℕ) (W) (hW : J + W = active h β p r) (hp : p ≤ r) (hr : r ≤ h) :
      P W 0 0 = (Prism.spin N (face k n') hβ).pressure (r - p) := by
    rw [← pressure_interval (k := k) (L := n') hβ i h p r hp hr]
    simp only [P, hW, pressure]
    congr 2
    funext σ
    simp [LayerBridge.Capacity.field]
    rfl
  have he : LayerBridge.Capacity.ratio (fun W => P W 0 0) X Y =
      Prism.cross (Prism.spin N (face k n') hβ).pressure n' m := by
    change P 0 0 0 + P (X + Y) 0 0 - P X 0 0 - P Y 0 0 = _
    rw [hP m (m + n') 0 (add_zero _) (by omega) hh, hP 0 h _ (active_split h β m n') (by omega) le_rfl,
      hP 0 (m + n') _ hX (by omega) hh, hP m h _ hY (by unfold h; omega) le_rfl, Prism.cross,
      show m + n' - m = n' by omega, show h - 0 = n' + 2 * m by unfold h; omega,
      show m + n' - 0 = n' + m by omega, show h - m = n' + m by unfold h; omega]
    ring
  rw [he] at hmain
  exact (le_abs_self _).trans hmain

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Cylinder
end
