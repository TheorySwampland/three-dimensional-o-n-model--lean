module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Probe.Screen.Geometry
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Projection.Band
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Evolution.Room

/-! A fitted stack admits the fixed probe radius for every exterior
leg. With just the first window present, the remote legs retain their
full radius, so the bound also pays for their later normalization. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Probe

open Filter
open Collision.Evolution (Budget Fits)
open Collision.Projection (band base probeSites sites_region probe_away remote_away)
open Collision.Ring (Stack)
open NonGaussian.Harmonic.Spatial (point)
open Replica.Free (Legs)

variable {ν : State} {z : UnitFn} {Δ R δ : ℝ} {Q : Budget ν z Δ} {S : Stack}
    {W : Peak.Windows} {hδ : 0 < δ}

private theorem build_screen {c : ℝ} {n k : ℕ} {P N : Legs} {b : Site → ℝ}
    (he : Ends W R c n k P N) (hr : 10 ≤ R) (hc : c ≤ W.r)
    (hw : ∀ i ∈ probeSites W n, point n i ∈ W.second.region)
    (hp : ∀ i ∈ probeSites W n, b i = W.r) (hn : ∀ l ∈ N, b l.2 ≤ R)
    (hl : ∀ l ∈ P, ∀ j, ∀ y ∈ (S.zone j).region, S.radius j / 4 ≤ dist (point n l.2) y)
    (hd : ∀ l ∈ N, ∀ j, ∀ y ∈ (S.zone j).region, b l.2 / 4 ≤ dist (point n l.2) y)
    (ho : ∀ i ∈ probeSites W n, ∀ j, ∀ y ∈ (S.zone j).region,
      max (S.radius j / 4) (W.r / 4) ≤ dist (point n i) y) :
    Ring.Screen n S.radius S.zone b P N (probeSites W n : Set Site) (height W Δ) Δ where
  left := hl
  right := hd
  plain i hi l hl _ := by
    obtain ⟨e,hi'⟩ := he.pos i hi
    exact (div_le_div_of_nonneg_right (hn l hl) (by norm_num)).trans
      (remote_gap hr (center_small hc hi') (he.neg l hl))
  one := le_max_left _ _
  bound i hi := by rw [hp i hi]; exact le_max_right _ _
  out i hi j y hy := (le_max_left _ _).trans (ho i hi j y hy)
  back i hi j y hy := by
    rw [hp i hi]
    exact (le_max_right _ _).trans (ho i hi j y hy)
  source l hl i hi := by
    rw [hp i hi]
    obtain ⟨e,hl'⟩ := he.pos l hl
    exact center_gap hc hl' (Or.inr (hw i hi))
  target l hl i hi :=
    (div_le_div_of_nonneg_right (hn l hl) (by norm_num)).trans
      (remote_gap hr (W.safe _ (Or.inr (hw i hi))).2.2 (he.neg l hl))

theorem screen (hf : Fits Q (band W R hδ) S) (hr : 10 ≤ R) (k : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, ∀ {P N : Legs}, Ends W R c n k P N →
      Ring.Screen n S.radius S.zone (fun _ => W.r) P N (probeSites W n : Set Site)
        (height W Δ) Δ := by
  obtain ⟨c,_,hc⟩ := hf.room
  have hle : 16*c ≤ W.r := hc.width.trans (min_le_left W.r δ)
  have hsmall : c ≤ W.r := by linarith only [hle,hc.pos]
  refine ⟨c,hc.pos,?_⟩
  filter_upwards [sites_region W] with n hw P N he
  refine build_screen (S := S) (b := fun _ => W.r) he hr hsmall hw (fun _ _ => rfl)
    (fun _ _ => by linarith only [hr,W.small]) ?_ ?_ ?_
  · intro l hl j y hy
    obtain ⟨e,hl'⟩ := he.pos l hl
    exact (le_max_right _ _).trans (hc.away hf (.inr hl') j y hy)
  · intro l hl j y hy
    linarith only [W.pos, remote_away hf (he.neg l hl) j hy]
  · intro i hi j y hy
    have hx := hw i hi
    have hb : point n i ∈ (band W R hδ).set := by
      change dist (point n i) W.g ≤ 2*W.r at hx
      exact Or.inl (Metric.mem_closedBall.mpr (by linarith only [hx,W.pos]))
    exact max_le ((hf.safe j).apart _ hb y hy) (by linarith only [W.pos,probe_away hf hx j hy])

theorem base_screen (W : Peak.Windows) {R : ℝ} (hr : 10 ≤ R) (Δ t : ℝ) (k : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ {P N : Legs}, Ends W R W.r n k P N →
      Ring.Screen n (base W t).radius (base W t).zone (toll W R n) P N
        (probeSites W n : Set Site) (height W Δ) Δ := by
  have hb (j : Fin 1) : (base W t).radius j = W.r ∧ (base W t).zone j = W.first := by
    rw [Subsingleton.elim j 0]
    exact ⟨rfl,rfl⟩
  filter_upwards [sites_region W] with n hw P N he
  refine build_screen (S := base W t) (b := toll W R n) he hr le_rfl hw
    (fun i hi => toll_probe hr (hw i hi)) (fun l hl => (he.toll_far l hl).le) ?_ ?_ ?_
  · intro l hl j y hy
    rw [(hb j).1]
    rw [(hb j).2] at hy
    obtain ⟨e,hl'⟩ := he.pos l hl
    exact center_gap le_rfl hl' (Or.inl hy)
  · intro l hl j y hy
    rw [(hb j).2] at hy
    rw [he.toll_far l hl, dist_comm]
    exact remote_gap hr (W.safe _ (Or.inl hy)).2.2 (he.neg l hl)
  · intro i hi j y hy
    rw [(hb j).2] at hy
    rw [(hb j).1, max_self, dist_comm]
    linarith only [W.pos, W.apart y hy _ (hw i hi)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Probe
