module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Diagonal.Record
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Jump.Prefix
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Jump.Tile

/-! Time on the ordinary bridge to an averaged endpoint.
The selected endpoints are used for the lower bound only. Both
factors on the right use the original probability, and no division
by a terminal response is needed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Diagonal

open StatisticalMechanics.PhaseDiagram NonGaussian.Bridge
open Scaling.Thermal Scaling.Thermal.Length
open Chain (see)
open Weak (level)
open Weak.Lower (bad)
open NonGaussian (betaChi)
open Jump (tile)

def terminalCost (K M e c : ℝ) := (4*K)^2 * (4*M*K*cost K*e^2) / c^2

theorem terminalCost_pos {K M e c : ℝ} (hk : 1 ≤ K) (hm : 0 < M)
    (he : 0 < e) (hc : 0 < c) : 0 < terminalCost K M e c := by
  have h := cost_pos hk
  unfold terminalCost
  positivity

private theorem units {n m a u v x z V b c M K e : ℝ} (hn : 0 < n) (hm : 0 < m)
    (hv : 0 < v) (hc : 0 < c) (hV : 0 < V) (hb : 0 < b)
    (h : (a * (c * u * m * n))^2 ≤
      (4*K)^2 * (x * (4*M*K*cost K*(e*v)^2*n^2 / (V*b) * z))) :
    a^2 * (u/v)^2 ≤ terminalCost K M e c * (x/m * z / m / (V*b)) := by
  apply le_of_mul_le_mul_right _ (show 0 < (c*v*m*n)^2 by positivity)
  refine le_trans (le_of_eq ?_) (h.trans_eq ?_)
  · field_simp
  unfold terminalCost
  field_simp

variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I]
    {G : NonGaussian.Bridge.Graph I E} {q : I → ℝ} {P : Site → I}
    {D W F F' : Finset Site} {K M g b V : ℝ}

private theorem Local.cross (h : Local G q D P W K g b) (hq : 0 ≤ q)
    (hV : 0 < V) (hn : V ≤ D.card) (hm : 0 ≤ M) (y v : I)
    (hp : 0 < ∑ i ∈ D, response G q v (P i))
    (hu : ∀ i ∈ D, (D.card:ℝ) * response G q v (P i) ≤
      M * ∑ j ∈ D, response G q v (P j)) :
    (∑ i ∈ D, response G q y (P i) * response G q (P i) v)^2 ≤
      response G q y v * (4*M*K*cost K*g^2*(D.card:ℝ)^2 / (V*b) * see G q y v (clock q D P)) := by
  have hk := h.pos
  have hg := h.positive
  have hr := Jump.weighted G q y v D P (U := K*g) h.nonempty hm
    (fun i hi => (h.sum (h.inside hi) h.inside).trans_eq (by ring)) hp hu
  have ht := h.charge_radius hq hg (show g ≤ 1*g by simp) hV hn y v
  rw [Chain.see_mul] at ht
  have hs := (div_le_iff₀ (mul_pos (sq_pos_of_pos h.card_pos) hg)).mp ht
  refine (Jump.gram_window G q y v D P).trans
    (mul_le_mul_of_nonneg_left (hr.trans ?_) (response_nonneg ..))
  exact (mul_le_mul_of_nonneg_left hs (by positivity)).trans_eq (by ring)

private theorem Local.collect (h : Local G q D P W K g b) (hq : 0 ≤ q)
    (hV : 0 < V) (hn : V ≤ D.card) (hm : 0 ≤ M)
    (hf : F' ⊆ F) (y : I) (hp : ∀ v ∈ F', 0 < ∑ i ∈ D, response G q (P v) (P i))
    (hu : ∀ v ∈ F', ∀ i ∈ D, (D.card:ℝ) * response G q (P v) (P i) ≤
      M * ∑ j ∈ D, response G q (P v) (P j)) :
    (∑ v ∈ F', ∑ i ∈ D, response G q y (P i) * response G q (P i) (P v))^2 ≤
      (∑ v ∈ F, response G q y (P v)) * (4*M*K*cost K*g^2*(D.card:ℝ)^2 / (V*b) *
        ∑ v ∈ F, see G q y (P v) (clock q D P)) := by
  let C := 4*M*K*cost K*g^2*(D.card:ℝ)^2 / (V*b)
  have hh (v : Site) : 0 ≤ C * see G q y (P v) (clock q D P) := by
    have hk := h.pos
    have hb := h.double
    have hc := cost_pos h.one
    rw [first_moment G q D P y (P v) hq]
    exact mul_nonneg (by unfold C; positivity) (div_nonneg
      (Finset.sum_nonneg fun _ _ => Arrival.four_nonneg ..) zero_le_two)
  rw [Finset.mul_sum _ _ (4*M*K*cost K*g^2*(D.card:ℝ)^2 / (V*b))]
  refine le_trans ?_ (mul_le_mul
    (Finset.sum_le_sum_of_subset_of_nonneg hf (f := fun v => response G q y (P v))
      (fun _ _ _ => response_nonneg ..))
    (Finset.sum_le_sum_of_subset_of_nonneg hf (f := fun v => C * see G q y (P v) (clock q D P))
      (fun _ _ _ => hh _))
    (Finset.sum_nonneg fun _ _ => hh _) (Finset.sum_nonneg fun _ _ => response_nonneg ..))
  exact Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul F' (fun _ _ => response_nonneg ..)
    (fun _ _ => hh _) (fun v hv => h.cross hq hV hn hm y (P v) (hp v hv) (hu v hv))

variable {β c e : ℝ} {s t : ℕ}

theorem Local.terminal (h : Local G q D P W K (e * level β t ^ 2) b)
    (hq : 0 ≤ q) (ht : 1 ≤ t) (hD : (t:ℝ)^3 ≤ D.card) (he : 0 < e)
    (hc : 0 < c) (hM : 0 ≤ M) (hF : F.Nonempty) (hf : F' ⊆ F)
    (hp : ∀ v ∈ F', 0 < ∑ i ∈ D, response G q (P v) (P i))
    (hu : ∀ v ∈ F', ∀ i ∈ D, (D.card:ℝ)*response G q (P v) (P i) ≤
      M * ∑ j ∈ D, response G q (P v) (P j))
    (hv : c * level β s ^ 2 * F.card * D.card ≤ ∑ v ∈ F', ∑ i ∈ D, response G q (P i) (P v))
    (y : I) :
    Jump.mean G q P D y ^ 2 * (level β s ^ 2 / level β t ^ 2) ^ 2 ≤
      terminalCost K M e c * (Jump.mean G q P F y *
        (∑ v ∈ F, see G q y (P v) (clock q D P)) / F.card / ((t:ℝ)^3 * b)) := by
  have hV : 0 < (t:ℝ)^3 := pow_pos (Nat.cast_pos.mpr ht) _
  have hU : 0 < level β t ^ 2 := pos_of_mul_pos_right h.positive he.le
  have ha : 0 ≤ Jump.mean G q P D y :=
    div_nonneg (Finset.sum_nonneg fun _ _ => response_nonneg ..) h.card_pos.le
  have hb : Jump.mean G q P D y * (c * level β s ^ 2 * F.card * D.card) ≤
      4*K * ∑ v ∈ F', ∑ i ∈ D, response G q y (P i) * response G q (P i) (P v) := by
    refine (mul_le_mul_of_nonneg_left hv ha).trans ?_
    simp only [Finset.mul_sum]
    refine Finset.sum_le_sum fun v _ => Finset.sum_le_sum fun i hi => ?_
    exact (mul_le_mul_of_nonneg_right (h.mean_cost y hi)
      (response_nonneg G q (P i) (P v))).trans_eq (by ring)
  have hh := pow_le_pow_left₀ (mul_nonneg ha (by positivity)) hb 2
  rw [mul_pow (4*K)] at hh
  unfold Jump.mean
  refine units h.card_pos (Nat.cast_pos.mpr hF.card_pos) hU hc hV h.double ?_
  exact hh.trans (mul_le_mul_of_nonneg_left (h.collect hq hV hD hM hf y hp hu) (sq_nonneg _))

/-- The selected set and its unnormalized lower bound are those
obtained by deleting the near and weak endpoints. -/
theorem Local.selected_time {ξ : ℝ} {L : ℕ} {z : Site}
    (h : Local G q (tile t z) P W K (e * level β t ^ 2) b)
    (hq : 0 ≤ q) (ht : 1 ≤ t) (he : 0 < e)
    (hβ : β ∈ Set.Ioc 0 betaChi) (hs : 1 ≤ s) (hL : 6 ≤ L)
    (hc : 0 < c) (hz : z ∈ box (2*s)) (hξ : 0 < ξ) (hu : ξ * (127:ℝ)^3 ≤ c/8)
    (hb : ((bad G q P (tile t z) s (c * X β s)).card:ℝ) ≤ (tile t z).card / 2)
    (hh : ∀ i ∈ tile t z, ∀ v ∈ box (3*s),
      response G q (P i) (P v) ≤ 2 * spinTwoPoint (XY.freeState β) (v-i))
    (hn : 2 * X β ((L+3)*t) ≤ c/8 * X β s) (y : I) :
    Jump.mean G q P (tile t z) y ^ 2 * (level β s ^ 2 / level β t ^ 2) ^ 2 ≤
      terminalCost K (2/ξ) e (c/1372) * (Jump.mean G q P (box (3*s)) y *
        (∑ v ∈ box (3*s), see G q y (P v) (clock q (tile t z) P)) /
        (box (3*s)).card / ((t:ℝ)^3 * b)) := by
  let D := tile t z
  let F := Jump.selected G q P β ξ D s L t z
  have hi : ∀ i ∈ D, i-z ∈ box (3*t) := fun _ ha => Jump.mem_tile.mp ha
  have hD : (t:ℝ)^3 ≤ D.card := by
    rw [show D = tile t z from rfl,Jump.tile_card]
    exact (Jump.tile_size ht).1
  have hF : (box (3*s)).Nonempty := ⟨0,by simp [Critical.mem_box_norm]⟩
  have hp (v : Site) :
      (∑ i ∈ D, response G q (P v) (P i)) = Jump.total G q P D v :=
    Finset.sum_congr rfl fun i _ => response_comm ..
  have hv : c/1372 * level β s ^ 2 * (box (3*s)).card * D.card ≤
      ∑ v ∈ F, ∑ i ∈ D, response G q (P i) (P v) := by
    rw [Weak.level_sq hβ]
    exact Jump.selected_bound G q P hβ hs hc.le hz hi hξ.le hu hb hh hn
  refine h.terminal hq ht hD he (by positivity) (by positivity) hF
    (Jump.selected_subset G q P) ?_ ?_ hv y
  · intro v hv'
    rw [hp]
    have hg := (Finset.mem_filter.mp hv').2.2
    exact (mul_pos (mul_pos hξ h.card_pos) (Jump.guide_pos hβ z v)).trans_le hg
  intro v hv' i hi'
  obtain ⟨hv'',hr,hg⟩ := Finset.mem_filter.mp hv'
  rw [response_comm,hp,div_mul_eq_mul_div,le_div_iff₀ hξ]
  have hx := (hh i hi' v hv'').trans (mul_le_mul_of_nonneg_left
    (Jump.guide_upper hβ (hi i hi') ((Nat.mul_le_mul_right t hL).trans hr)) zero_le_two)
  change (D.card:ℝ) * response G q (P i) (P v) * ξ ≤ 2 * Jump.total G q P D v
  linarith only [hg,mul_le_mul_of_nonneg_right hx (mul_nonneg (Nat.cast_nonneg (α := ℝ) D.card) hξ.le)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Diagonal
end
