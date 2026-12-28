module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Production.Price
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Remote.Local.Subtile

/-! Passing from the inner tile to any of its subtiles retains
the required neighborhood. Both comparisons are then read in the
very same depleted table on each of the two physical graphs. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Production

open Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open NonGaussian Bridge
open Scaling.Thermal Scaling.Thermal.Length
open Jump (tile tile_subset tile_card tile_size)
open Diagonal (Local)
open NonGaussian.Qualification (amplitude)
open Weak (level)
open Arrival (place)

open PhaseDiagram.Threshold (Side Cube)
open Critical (mem_box_norm)
open Region (position place_add mem_iff place_position place_mem)
open Remote (subtile_clear center_inside)
open NonGaussian (betaChi)

variable {ξ : ℝ} {R t M L l s B : ℕ} {β : Band} {z c : Site} {p : Price}
    {P : Side} {o : Cube P} {q : Cube P → ℝ}

theorem subtile_fresh (hp : 2*(L*t) < P.val)
    (h : Fresh (ball (L*t) (Region.place o z)) q) (hL : 12 ≤ L)
    (hr : 12*R ≤ t) (hc : tile R c ⊆ tile t z) :
    Fresh (ball (L*R) (Region.place o c)) q := by
  refine ⟨h.1,h.2.1,fun i hi => h.2.2 i ?_⟩
  let u := position (Region.place o c) i
  have hu : u ∈ box (L*R) := mem_iff.mp hi
  have hm : 3*t + L*R ≤ L*t := by
    nlinarith only [Nat.mul_le_mul_right t hL,Nat.mul_le_mul_left L hr,Nat.zero_le (L*t)]
  have hw : u+(c-z) ∈ box (L*t) := by
    rw [mem_box_norm]
    exact (norm_add_le _ _).trans
      ((add_le_add (mem_box_norm.mp hu) (mem_box_norm.mp (center_inside hc))).trans
        (by rw [add_comm]; exact_mod_cast hm))
  have he := place_mem hp (Region.place o z) hw
  rw [← place_add,add_assoc,sub_add_cancel,place_add] at he
  unfold u at he
  rwa [place_position] at he

def LocalAt {I E : Type} [Fintype I] [Fintype E] [DecidableEq I]
    (p : Price) (G : NonGaussian.Bridge.Graph I E) (q : I → ℝ)
    (F : Site → I) (β : ℝ) (z : Site) (t : ℕ) : Prop :=
  Local G q (tile t z) F (tile (2*t) z) p.K (p.e * level β t ^ 2)
    (amplitude (XY.freeState β) t)

theorem Pair.periodic (a : Pair p Label.critical ξ M R t)
    (hξ : 0 < ξ) (hl : 4 ≤ l) (hl' : l < L) (hL : 12 ≤ L) (hs : L*t ≤ s)
    (ha : ∀ᶠ P : Side in atTop, ∀ o : Cube P, ∀ q, q ≤ 1 →
      Anchor (Region.graph P) q (Region.place o) betaChi p.A
        (amplitude (XY.freeState betaChi) t) s t L)
    (h₁ : ∀ᶠ P : Side in atTop, ∀ (o : Cube P) (z : Site) (q : Cube P → ℝ),
      Fresh (ball (L*t) (Region.place o z)) q →
      LocalAt p (Region.graph P) q (Region.place o) betaChi z t)
    (h₂ : ∀ᶠ P : Side in atTop, ∀ (o : Cube P) (z : Site) (q : Cube P → ℝ),
      Fresh (ball (L*R) (Region.place o z)) q →
      LocalAt p (Region.graph P) q (Region.place o) betaChi z R)
    (hc : ∀ᶠ P : Side in atTop, ∀ (o : Cube P) (z : Site) (q : Cube P → ℝ),
      Fresh (ball (L*t) (Region.place o z)) q →
      Timed (Region.graph P) q (Region.place o) betaChi z t p.e p.U) :
    ∀ᶠ P : Side in atTop, Region.Labels P ξ (p.loss M) s t l L B := by
  filter_upwards [Susceptibility.Kernel.tendsto_side.eventually (eventually_gt_atTop (2*(4*s))),
    Region.eventual_full s,ha,h₁,h₂,hc] with P hp hf he hg hi ht
  refine a.scales.region hξ hl hl' (by omega) hs hp hf he ?_
  intro o z _ y _ q hq
  exact a.data (hg o z q hq)
    (fun c h => hi o c q (subtile_fresh (by omega) hq hL a.separated h))
    (ht o z q hq) y s L

theorem Pair.remote (a : Pair p β ξ M R t)
    {I E : Type} [Fintype I] [Fintype E] [DecidableEq I] {N : ℕ}
    (G : NonGaussian.Bridge.Graph I E) (π : ↥(box N) → I) (S : Finset I)
    (hξ : 0 < ξ) (hl : 4 ≤ l) (hl' : l < L) (hL : 12 ≤ L) (hs : L*t ≤ s)
    (ha : ∀ w f, Remote.Frame G π S f w (l*s) →
      (∀ x ∈ box (l*s), w+x ∈ box N) → ∀ q, q ≤ 1 →
      Anchor G q (π ∘ place N w) β p.A (amplitude (XY.freeState β) t) s t L)
    (h₁ : ∀ w f, Remote.Frame G π S f w (l*s) →
      (∀ x ∈ box (l*s), w+x ∈ box N) → ∀ z : Site, tile (2*t) z ⊆ box (3*s) →
      ∀ q, 0 ≤ q → q ≤ 1 → Linear.Clear (q ∘ π) (w+z) (L*t) →
      Jump.full G q (π ∘ place N w) β s → LocalAt p G q (π ∘ place N w) β z t)
    (h₂ : ∀ w f, Remote.Frame G π S f w (l*s) →
      (∀ x ∈ box (l*s), w+x ∈ box N) → ∀ z : Site, tile (2*R) z ⊆ box (3*s) →
      ∀ q, 0 ≤ q → q ≤ 1 → Linear.Clear (q ∘ π) (w+z) (L*R) →
      Jump.full G q (π ∘ place N w) β s → LocalAt p G q (π ∘ place N w) β z R)
    (hc : ∀ w f, Remote.Frame G π S f w (l*s) →
      (∀ x ∈ box (l*s), w+x ∈ box N) → ∀ z ∈ box (2*s),
      ∀ q, 0 ≤ q → q ≤ 1 → Linear.Clear (q ∘ π) (w+z) (L*t) →
      Jump.full G q (π ∘ place N w) β s → Timed G q (π ∘ place N w) β z t p.e p.U) :
    Remote.Labels G π S β ξ (p.loss M) s t l L B := by
  refine a.scales.remote hξ hl hl' (by omega) hs
    (fun w f hf q hq hu => ha w f hf hq.room q hu) ?_
  intro w f hf hm z hz y _ q hn hu hq hfull
  exact a.data (h₁ w f hf hm z (Remote.double_inside hL hs hz) q hn hu hq hfull)
    (fun c h => h₂ w f hf hm c (Remote.subtile_inside hL hs hz a.separated h)
      q hn hu (subtile_clear hq hL a.separated h) hfull)
    (hc w f hf hm z hz q hn hu hq hfull) y s L

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Production
end
