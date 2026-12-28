module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Diagonal.Physical.Transfer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Diagonal.Local
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Ratio.Axis
import ONModel3D.QuantumFieldTheory.SpinField.Critical.Probe
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Label.Square
import ONModel3D.StatisticalMechanics.Stiffness.Compact.Local

/-! At bounded radii the mark itself supplies a unit term in the
two-label sum. This also covers a sampling set with just one point. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Diagonal

open NonGaussian.Bridge StatisticalMechanics.PhaseDiagram
open Scaling.Thermal Scaling.Thermal.Length
open XY NonGaussian
open Jump (tile mem_tile)
open Scaling.Collision.Fusion (A B)
open Arrival (place four four_nonneg)

variable {I E α : Type} [Fintype I] [Fintype E] [DecidableEq I]
    {G : NonGaussian.Bridge.Graph I E} {q : I → ℝ} {D V : Finset α} {P : α → I} {i : α} {K g b : ℝ}

theorem self_pair (G : NonGaussian.Bridge.Graph I E) (q : I → ℝ) {x : I} (h : q x = 1) :
    four G x x x x q = 1 := by
  rw [Jump.four_formula, h, Real.sqrt_one, div_self', XY.fourier_one]
  simp only [one_mul]

theorem trivial_spread (hi : i ∈ D) (hD : D ⊆ V) (hfull : q (P i) = 1)
    (he : ∀ u ∈ D, response G q (P u) (P i) ≤ 1)
    (hK : 0 < K) (hg : 0 < g) (hb : b ≤ 1) (hu : 2 ≤ K * g * b)
    (hl : (D.card:ℝ)^2 * g * b ≤ K) :
    Spread G q D P V K g b i D := by
  have h₁ : 1 ≤ K * g :=
    one_le_two.trans (hu.trans (mul_le_of_le_one_right (mul_pos hK hg).le hb))
  refine ⟨hD, ⟨D, Finset.Subset.refl _, Finset.Subset.refl _,
    mul_le_mul_of_nonneg_right (by norm_num) (Nat.cast_nonneg _)⟩,
    fun u h => (he u h).trans h₁, ?_, ?_⟩
  · intro u h v h'
    have hw := Jump.wick G q (P u) (P v) (P i) (P i)
    rw [response_comm G q (P i) (P v)] at hw
    have hc := mul_le_mul (he u h) (he v h') (response_nonneg ..) zero_le_one
    exact hw.trans (by linarith only [hc,hu])
  · refine hl.trans (le_mul_of_one_le_right hK.le ?_)
    refine le_trans ?_ (Finset.single_le_sum (f := fun u =>
      ∑ v ∈ D, four G (P u) (P v) (P i) (P i) q)
      (fun _ _ => Finset.sum_nonneg fun _ _ => four_nonneg ..) hi)
    exact (self_pair G q hfull).symm.trans_le (Finset.single_le_sum
      (f := fun v => four G (P i) (P v) (P i) (P i) q) (fun _ _ => four_nonneg ..) hi)

theorem bounded_density (β : Band) {t T : ℕ} (ht : 1 ≤ t) (hT : t ≤ T) :
    1 / (T:ℝ)^3 ≤ A (freeState β) t ∧ A (freeState β) t ≤ 27 := by
  have hn := (Return.Active.band β).regular.nonneg
  have ht' : 0 < (t:ℝ) := by positivity
  rw [A]
  constructor
  · exact (div_le_div_of_nonneg_left zero_le_one (by positivity)
      (pow_le_pow_left₀ ht'.le (Nat.cast_le.mpr hT) 3)).trans
        (div_le_div_of_nonneg_right (Critical.one_le_susceptibility hn _) (by positivity))
  rw [div_le_iff₀ (by positivity)]
  have hbox : ((box t).card:ℝ) ≤ 27 * (t:ℝ)^3 := by
    have h := StatisticalMechanics.Stiffness.Compact.box_card_le 1 ht
    norm_num at h
    exact h
  refine le_trans ?_ hbox
  change (∑ x ∈ box t, spinTwoPoint (freeState β) x) ≤ _
  simpa only [nsmul_eq_mul,mul_one] using Finset.sum_le_card_nsmul (box t)
    (spinTwoPoint (freeState β)) 1 (fun x _ => le_trans (le_abs_self _) (abs_spinTwoPoint_le_one _ x))

theorem sample_size {D : Finset Site} {z : Site} {t : ℕ} (ht : 1 ≤ t)
    (hd : D ⊆ tile t z) : (D.card:ℝ) ≤ 343 * (t:ℝ)^3 := by
  refine (Nat.cast_le.mpr (Finset.card_le_card hd)).trans ?_
  rw [Jump.tile_card]
  exact (Jump.tile_size ht).2

/-- Upper prices in the full state on the very same set used for
the lower estimate. These prices survive the periodic limit. -/
structure FreeBounds (β : Band) (K g b : ℝ) (i : Site) (V : Finset Site) : Prop where
  leg : ∀ u ∈ V, spinTwoPoint (freeState β) (i-u) ≤ K * g
  upper : ∀ u ∈ V, ∀ v ∈ V, fourPoint (freeState β) i i u v ≤ K * g * b

theorem bounded_spread {e : ℝ} {T : ℕ} (he : 0 < e) (hT : 1 ≤ T) :
    ∃ K₀ > (0:ℝ), ∀ K ≥ K₀, ∀ (β : Band) (t : ℕ), 1 ≤ t → t ≤ T →
      ∀ L ≥ (6:ℕ), ∀ (N : ℕ) (w z : Site) (q : ↥(box N) → ℝ),
      Linear.Clear q (w+z) (L*t) → ∀ D ⊆ tile t z, ∀ i ∈ D,
        Spread (freeGraph (in_band β.property).1.le (box N)) q D (place N w)
          (tile (2*t) z) K (e * A (freeState β) t) (B (freeState β) t) i D ∧
        FreeBounds β K (e * A (freeState β) t) (B (freeState β) t) i D := by
  let d := Critical.Drop.axial (freeState (betaChi / 2)) T ^ 2
  have hd : 0 < d :=
    sq_pos_of_pos (free_axial_pos (half_pos NonGaussian.Threshold.betaChi_pos) _)
  let p := e * (1/(T:ℝ)^3) * d
  have hp : 0 < p := by unfold p; positivity
  let M := (343 * (T:ℝ)^3)^2 * (e * 27)
  have hm : 0 < M := by unfold M; positivity
  refine ⟨max M (2/p), hm.trans_le (le_max_left ..), ?_⟩
  intro K hk β t ht hT' L hL N w z q hq D hD i hi
  have hK := hm.trans_le ((le_max_left ..).trans hk)
  have hn := Return.Active.band β
  have hb := in_band β.property
  have hA := hn.A_pos ht
  have hB' := Ratio.amplitude_le_one hb.1.le t
  have hh := bounded_density β ht hT'
  have hv := (sample_size ht hD).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (Nat.cast_nonneg (α := ℝ) t) (Nat.cast_le.mpr hT') 3)
    (by norm_num : (0:ℝ) ≤ 343))
  have htwo : 2 ≤ K * (e * A (freeState β) t) * B (freeState β) t := by
    have he' : p ≤ e * A (freeState β) t * B (freeState β) t :=
      mul_le_mul (mul_le_mul_of_nonneg_left hh.1 he.le) (Ratio.floor β.property hT') hd.le
        (mul_pos he hA).le
    rw [mul_assoc]
    exact ((div_le_iff₀ hp).mp ((le_max_right ..).trans hk)).trans
      (mul_le_mul_of_nonneg_left he' hK.le)
  refine ⟨?_,?_⟩
  swap
  · refine ⟨?_,?_⟩
    · intro u _
      exact ((le_abs_self _).trans (abs_spinTwoPoint_le_one _ _)).trans
        (one_le_two.trans (htwo.trans (mul_le_of_le_one_right
          (mul_pos hK (mul_pos he hA)).le hB')))
    · intro u _ v _
      rw [← Return.Label.corr_four]
      exact (Dipole.corr_le_one ..).trans (one_le_two.trans htwo)
  refine trivial_spread hi (fun _ h => enlarge_tile (hD h)) ?_ ?_ hK
    (mul_pos he hA) hB' htwo ?_
  · apply hq.intact
    rw [Arrival.cube, coordinates hL hq (enlarge_tile (hD hi)), add_sub_add_left_eq_sub]
    have h := Nat.mul_le_mul_right t hL
    exact Critical.Cut.box_subset (by omega) (mem_tile.mp (hD hi))
  · intro u _
    exact (Arrival.response_le hb.1.le hq.upper _ _).trans
      ((le_abs_self _).trans (abs_spinTwoPoint_le_one ..))
  · refine (mul_le_of_le_one_right
      (mul_nonneg (sq_nonneg _) (mul_pos he hA).le) hB').trans ?_
    exact (mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) hv 2)
      (mul_le_mul_of_nonneg_left hh.2 he.le) (mul_pos he hA).le (sq_nonneg _)).trans
        ((le_max_left ..).trans hk)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Diagonal
end
