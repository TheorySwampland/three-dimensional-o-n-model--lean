module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Rotation.ChartLimit
public import NonzeroQFT.RegularityCoordinate
public import NonzeroQFT.RegularityOrder
public import NonzeroQFT.AngularOrdering

/-! Rank once, along a single separating axis, and use that rank
for translations in all three directions. This allows coordinate
coincidences on either of the two transverse axes. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Rotation

open MeasureTheory Filter QFTInfra.Foundation
open Metric Set
open scoped Topology NNReal Classical
open ConstructiveQFT.Model.Ising3D.ScalingLimit
  (configurationSuffixShift dist_le_of_configurationSuffixShift
    exists_strict_rank_cut exists_strictMono_time_reindex)

variable {N : ℕ+} {M : MomentFamily N} {n : ℕ}

def moving (S : Set (Fin n)) (v : Point 2) (x : Config 2 n) : Config 2 n :=
  fun j => x j + if j ∈ S then v else 0

@[simp] theorem moving_zero (S : Set (Fin n)) (x : Config 2 n) : moving S 0 x = x := by
  funext j
  simp only [moving,ite_self,add_zero]

def LocalCut (M : MomentFamily N) : Prop :=
  ∀ (n : ℕ) (a : Fin n → Fin N) (x : Config 2 n) (i j : Fin 3),
    Function.Injective x → ∀ (S : Set (Fin n)) (b : ℝ),
    (∀ u ∉ S, x u i < b) → (∀ u ∈ S, b < x u i) →
    ∃ R > (0:ℝ), ∃ C ≥ (0:ℝ), ∀ᶠ m in atTop, ∀ y ∈ ball x R, ∀ t : ℝ, |t| < R →
      |mollify M a m (moving S (t • axis j) y) - mollify M a m y| ≤ C * |t|

private theorem shift_eq (rank : Equiv.Perm (Fin n)) (i : Fin 3) (k : Fin n)
    (t : ℝ) (x : Config 2 n) :
    configurationSuffixShift rank i k.val t x =
      moving {a | k ≤ rank a} (t • axis i) x := by
  funext a b
  by_cases h : k ≤ rank a
  · have hk : k.val ≤ (rank a).val := h
    by_cases hb : b = i <;> simp [configurationSuffixShift,h,hk,hb,moving,axis]
  · have hk : ¬ k.val ≤ (rank a).val := h
    simp [configurationSuffixShift,h,hk,moving]

theorem LocalCut.localMollifier (hc : LocalCut M) : LocalMollifier M := by
  intro n a x hx
  have hi := chart_injective hx
  obtain ⟨i,hi'⟩ := hx
  obtain ⟨π,hπ⟩ := exists_strictMono_time_reindex i x hi'
  let e := π.symm
  have hcut (p : Fin 3 × Fin n) :
      ∃ R > (0:ℝ), ∃ C ≥ (0:ℝ), ∀ᶠ m in atTop, ∀ y ∈ ball x R, ∀ t : ℝ, |t| < R →
      |mollify M a m (configurationSuffixShift e p.1 p.2.val t y) - mollify M a m y| ≤ C * |t| := by
    obtain ⟨b,hL,hR⟩ := exists_strict_rank_cut (fun u => x u i) e hπ p.2
    simp only [shift_eq e p.1 p.2]
    exact hc n a x i p.1 hi {u | p.2 ≤ e u} b hL hR
  choose r hr C hC H using hcut
  have hnear (p) : ∀ᶠ R : ℝ in 𝓝[>] 0, R ≤ r p :=
    ((eventually_lt_nhds (hr p)).filter_mono nhdsWithin_le_nhds).mono fun _ h => h.le
  have hpos : ∀ᶠ R : ℝ in 𝓝[>] 0, 0 < R := self_mem_nhdsWithin
  obtain ⟨R,hR,hle⟩ := (hpos.and (eventually_all.mpr hnear)).exists
  have hR' : 0 < R := hR
  let B := ∑ p, C p
  have hB : 0 ≤ B := Finset.sum_nonneg fun p _ => hC p
  refine ⟨R/4,by positivity,⟨2 * (↑(2+1 : ℕ) : ℝ) * n * B,by positivity⟩,?_⟩
  filter_upwards [eventually_all.mpr H] with m hm
  apply LipschitzOnWith.of_dist_le_mul
  intro y hy z hz
  apply dist_le_of_configurationSuffixShift _ (fun _ => e) hR' hB _ hy hz
  intro j k hk u hu t ht
  let p : Fin 3 × Fin n := (j,⟨k,hk⟩)
  apply (hm p u (ball_subset_ball (hle p) hu) t (ht.trans_le (hle p))).trans
  exact mul_le_mul_of_nonneg_right
    (Finset.single_le_sum (f := C) (fun q _ => hC q) (Finset.mem_univ p)) (abs_nonneg t)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Rotation
end
