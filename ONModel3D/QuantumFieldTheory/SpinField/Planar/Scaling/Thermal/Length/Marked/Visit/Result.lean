module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Marked.Visit.Disk
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Arrival.Free
import ONModel3D.QuantumFieldTheory.SpinField.Critical.CutCount

/-! A pointwise second moment for every chosen near endpoint.
The starting endpoint, the box size, the band temperature and the
near dyadic radius may all vary. The only record used here is the
upper history of the double-charge amplitude at the near radius. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Marked.Visit

open NonGaussian NearLeg Bridge StatisticalMechanics.PhaseDiagram XY Filter
open Collision.Fusion (A B)
open Current.Twist.Row
open Relative (duration)
open Critical (mem_box_norm)
open Arrival (place)

variable {ρ F : ℝ} {j R : ℕ} {x v : Site}

theorem translate {I E : Type} [Fintype I] [Fintype E] [DecidableEq I]
    (G : Bridge.Graph I E) (q : I → ℝ) (D : Finset Site) (P : Site → I) (v : Site) (a b : I) :
    Label.second G q D P b a =
      Label.second G q (D.image (· - v)) (fun z => P (v + z)) b a := by
  have he : Label.clock q (D.image (· - v)) (fun z => P (v + z)) = Label.clock q D P := by
    funext r
    rw [Label.clock, Label.clock, Finset.sum_image
      (show Set.InjOn (· - v) (↑D : Set Site) from fun _ _ _ _ h => sub_left_inj.mp h)]
    exact Finset.sum_congr rfl fun y _ => by rw [show v + (y - v) = y by abel]
  simp only [Label.second, he]

theorem finite_second (hρ : 0 ≤ ρ) (hρ' : ρ < 3) (hF : 1 ≤ F) :
    ∃ C > (0 : ℝ), ∀ (β : Band) {Λ : Finset Site} {j R : ℕ} {x v : Site} (P : Site → ↥Λ),
      8 * 2^j ≤ R → (R : ℝ) ≤ ‖x‖ → v ∈ box (2^j / 4) →
      (P x).val = x → (∀ y ∈ box (2^j / 4), (P y).val = y) →
      Charge.Regular (B (freeState β)) (-ρ) F (2^j) →
      Label.second (freeGraph (in_band β.property).1.le Λ) 1 (box (2^j / 4)) P (P x) (P v) ≤
        C * A (freeState β) R * (((2 : ℝ)^j)^3 * B (freeState β) (2^j))^2 := by
  obtain ⟨K, hK, hk⟩ := disk hρ hρ'
  have hF₀ := zero_lt_one.trans_le hF
  refine ⟨(K * F)^2, by positivity, ?_⟩
  intro β Λ j R x v P hr hx hv hx' hp hreg
  let D := box (2^j / 4)
  let S := D.image (· - v)
  let r := (2 : ℕ)^j
  have hsub : S ⊆ box r := by
    intro z hz
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hz
    refine Critical.Cut.box_subset (show 2 * (r / 4) ≤ r by omega) ?_
    exact Critical.sub_mem_double_box hy hv
  have ht (z) (hz : z ∈ S) : (P (v + z)).val = (P v).val + z := by
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hz
    rw [hp v hv, show v + (y - v) = y by abel, hp y hy]
  have hi : 8 * (2 : ℝ) ^ j ≤ R := by exact_mod_cast hr
  have hd : (R : ℝ) ≤ 2 * dist (P v).val (P x).val := by
    have hv' : ‖v‖ ≤ (2 : ℝ)^j := by
      simpa [r] using mem_box_norm.mp
        (Critical.Cut.box_subset (show r/4 ≤ r by omega) hv)
    have he := dist_triangle x v 0
    rw [dist_zero_right, dist_zero_right, dist_comm x v] at he
    rw [hp v hv, hx']
    linarith only [hx, hi, hv', he, norm_nonneg v]
  have hn := Return.Active.band β
  have ha := hn.A_pos (show 0 < R from lt_of_lt_of_le (by positivity) hr)
  have hw := hn.width_pos ρ j
  rw [translate _ _ _ _ v]
  refine (hk β (P v) (P x) (fun z => P (v + z)) hsub ht hi hd).trans ?_
  have hh := mul_le_mul_of_nonneg_left (Ratio.Mark.width_same hreg)
    (by positivity : 0 ≤ ((2 : ℝ)^j)^3)
  rw [duration]
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
    (mul_le_mul_of_nonneg_left hh hK.le) 2) ha.le).trans_eq (by ring)

theorem second (hρ : 0 ≤ ρ) (hρ' : ρ < 3) (hF : 1 ≤ F) :
    ∃ C > (0 : ℝ), ∀ (β : Band) {j R : ℕ} {x v : Site},
      8 * 2^j ≤ R → (R : ℝ) ≤ ‖x‖ → v ∈ box (2^j / 4) →
      Charge.Regular (B (freeState β)) (-ρ) F (2^j) →
      ∀ᶠ N in atTop, Label.second (freeGraph (in_band β.property).1.le (box N)) 1
        (box (2^j / 4)) (place N 0) (place N 0 x) (place N 0 v) ≤
        C * A (freeState β) R * (((2 : ℝ)^j)^3 * B (freeState β) (2^j))^2 := by
  obtain ⟨C, hC, hc⟩ := finite_second hρ hρ' hF
  refine ⟨C, hC, ?_⟩
  intro β j R x v hr hx hv hreg
  filter_upwards [StatisticalMechanics.eventually_subset_box (insert x (box (2^j / 4)))]
    with N hN
  have he (z : Site) (hz : z ∈ box N) : (place N 0 z).val = z := by
    simpa only [zero_add] using Arrival.place_eq (z := 0) (N := N) (t := N)
      (fun _ hw => by simpa only [zero_add] using hw) z hz
  exact hc β (place N 0) hr hx hv
    (he _ (hN (Finset.mem_insert_self _ _)))
    (fun _ hz => he _ (hN (Finset.mem_insert_of_mem hz))) hreg

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Marked.Visit
