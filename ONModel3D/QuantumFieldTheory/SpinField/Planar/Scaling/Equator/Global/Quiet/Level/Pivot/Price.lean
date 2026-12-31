module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Pivot.Scale
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Pivot.Schedule
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Pivot.Reverse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A finite list of junctions suffices for the sweep. The underlying
graph need only be circular on the shoulders away from that list, at
the pivot itself and just before the transverse far end. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Pivot

open Metric Real Set
open Strong.Edge (Shoulder)

structure Pieces (D : Set ℂ) (r s : ℝ) : Prop where
  edge : CircleOn D (sides r (r/10000) (-1)) r
  centre : CircleOn D (ball 0 s) r
  arcs : ∃ J : Finset ℝ, J.card < 20 ∧ ∀ t ∈ Ioc 0 (r-r/10000),
    ∀ a ∈ Icc (t/10^12) (t/10^6), clear J t a → ∀ e : ℝ, |e| = 1 →
      CircleOn D (margin t a e) r

variable {D W : Set ℂ} {r l s g t a e : ℝ} {z : ℂ}

theorem end_small (hr : 0 < r) : sides r (r/10000) (-1) ⊆ ball 0 r := by
  intro z hz
  have hi := hz.1
  have hx : 0 < z.re := by linarith only [hi.2,hr]
  have hh := Complex.norm_le_abs_re_add_abs_im z
  rw [abs_of_pos hx] at hh
  exact mem_ball_zero_iff.mpr (by linarith only [hi.1,hz.2,hh,hr])

theorem mid_small (hr : 0 < r) (ht : t ∈ Ioc 0 (r-r/10000))
    (ha : a ≤ t/10^6) (he : |e| = 1) : sides t a e ⊆ ball 0 r := by
  intro z hz
  exact mem_ball_zero_iff.mpr ((sides_norm ht.1.le he hz).trans_le
    (by linarith only [hr,ht.2,ha]))

theorem Strip.route (p : Strip D W r l s g) (h : Pieces D r s)
    (hl : l ≤ 1/10^15) : Route D r l g := by
  have ht := p.size.1
  have ha := p.graph.tilted p.arc p.time
  have hb := p.graph.tilted p.arc (t := 0) ⟨le_rfl,by norm_num⟩
  rw [swing_zero] at hb
  have hm : |l| ≤ 1/10^15 := by rwa [abs_of_nonneg p.time.1]
  refine ⟨circular_shoulder hb p.floor (by norm_num) (by positivity)
    ⟨ht.le,by linarith only [ht]⟩ (by linarith only [ht]) (end_small ht) h.edge,?_,?_⟩
  · intro t hu
    obtain ⟨J,hJ,hj⟩ := h.arcs
    obtain ⟨a,hs,hc⟩ := choose_scale hu.1 hJ
    have hp : 0 < a := by linarith only [hs.1,hu.1]
    have hi : t ∈ Icc 0 (10^12*a) := ⟨hu.1.le,by linarith only [hs.1]⟩
    have hr : a ≤ r := by linarith only [hs.2,hu.2,ht]
    have hn : |(-1:ℝ)| = 1 := by norm_num
    have hh := hj t hu a hs hc
    exact ⟨a,hs,circular_shoulder hb p.floor hn hp hi hr (mid_small ht hu hs.2 hn)
      ((hh _ hn).restrict (sides_margin hp)),
      circular_shoulder ha p.roof abs_one hp hi hr (mid_small ht hu hs.2 abs_one)
        ((hh _ abs_one).swing fun _ hz => spin_margin hm abs_one hp hi hz)⟩
  intro t hu e he
  have hi : sides 0 t e ⊆ ball 0 s := fun _ hz =>
    mem_ball_zero_iff.mpr ((sides_norm le_rfl he hz).trans_le
      (by linarith only [hu.2,p.inside,p.positive]))
  have hg := h.centre.swing (A := sides 0 t e) (l := l) fun z hz =>
    mem_ball_zero_iff.mpr (by rw [spin_norm]; exact mem_ball_zero_iff.mp (hi hz))
  have h₀ := circular_shoulder ha p.roof he hu.1
    ⟨le_rfl,by linarith only [hu.1]⟩ (by linarith only [p.inside,p.small,hu.1,hu.2])
    (hi.trans (ball_subset_ball p.small)) hg
  simpa only [Complex.ofReal_zero] using h₀

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Pivot
end

/-! A single pivot on a piecewise circular boundary. The main term
uses the relative size of the observation. Only the deleted chip
requires a one-circle estimate, on the reverse side. -/

noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Pivot

open Metric Real Set Loop.Time
open Strong.Hinge (Paid)
open Refined.Cell (Seam)
open UniqueCFT.Modular.Inclusion (Ground)
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Entropy.PulseWord.Algebra
open scoped ENNReal

structure Path (D W : Set ℂ) (r l s : ℝ) : Prop where
  size : r ∈ Ioc (0:ℝ) (1/1000)
  time : l ≤ 1/10^16
  high : ∀ z ∈ D, ‖z‖ < 2*r → 10^16*z.im ≤ ‖z‖
  low : ∀ z ∉ D, ‖z‖ < 2*r → -‖z‖ ≤ 10^16*z.im
  room : ∀ t ∈ Ioc 0 r, ball (t:ℂ) (t/100) ⊆ W
  pivot : ball 0 s ⊆ W
  width : s ∈ Ioc 0 r
  pieces : Pieces D r s

variable {D W L R Y : Set ℂ} {r l s g t a d b C : ℝ}

theorem Path.thin (h : Path D W r l s) (ht : |t| ≤ 1/10^16) :
    Thin (swing D t) r := by
  have hi (z : ℂ) : |(spin (-t) z).im-z.im| ≤ (1/10^16)*‖z‖ := by
    have hh := spin_delta_im (-t) z
    rw [abs_neg] at hh
    exact hh.trans (mul_le_mul_of_nonneg_right ht (norm_nonneg _))
  constructor
  · intro z hz hr
    have hh := h.high (spin (-t) z) hz (by rwa [spin_norm])
    rw [spin_norm] at hh
    linarith only [hh,(abs_le.mp (hi z)).1,norm_nonneg z]
  intro z hz hr
  have hh := h.low (spin (-t) z) hz (by rwa [spin_norm])
  rw [spin_norm] at hh
  linarith only [hh,(abs_le.mp (hi z)).2,norm_nonneg z]

theorem Path.strip (h : Path D W r l s) (p : Track D W L R Y r l d) (hw : IsOpen W)
    (hg : g ∈ Ioc 0 s) : Strip D W r l s g := by
  have hh := h.thin (t := 0) (by norm_num)
  rw [swing_zero] at hh
  exact ⟨p.graph,p.arc,hw,h.size,p.endTime,hh,
    h.thin (by rw [abs_of_nonneg p.endTime.1]; exact h.time),h.room,
    (ball_subset_ball (by linarith only [hg.1,hg.2])).trans h.pivot,hg.1,hg.2,h.width.2⟩

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {ξ : ℝ → H} {T : ℝ} {τ : ℕ → ℝ} {V : Filter Light.Index}

local notation "𝓜" => planeNet G.net

theorem Track.price [TopologicalSpace.SeparableSpace H]
    (p : Track D W L R Y r l d) (h : Path D W r l s)
    (q : Lower.Source G τ V) (v : Vacuum (ξ T))
    (hr : Corner.Rotations G ξ) (hc : ∀ U, IsOpen U → Set.Nonempty U → Cyclic (𝓜 U) G.vacuum)
    (ho : IsOpen L) (ho' : IsOpen R) (hy : IsOpen Y) (hw : IsOpen W)
    (hb : Bornology.IsBounded R) (he : L ⊆ R) (hd : Disjoint R Y)
    (hs : Seam 𝓜 (frontier W)) (hs' : Seam 𝓜 (frontier (sector D r l)))
    (hD : Seam 𝓜 (frontier D)) (hC : 0 ≤ C) (hu : Uniform (ξ T) 𝓜 C)
    (ha : |a| ≤ 11) (hg : 0 < g) (ht : 10000000*g ≤ s)
    (hR : R ∩ ball 0 (2*s) = Strong.Hinge.arc (axis 0) a ∩ ball 0 (2*s))
    (hY : Disjoint Y (ball 0 (2*s))) (hp : Paid (ξ T) 𝓜 (s/2) (4*g) (-a) b) :
    chargeAt (ξ T) (𝓜 L) (𝓜 R) (𝓜 Y) ≤
      ENNReal.ofReal (4*d/l) * ENNReal.ofReal ((10^15 * log (exp 1/g))*C) + ENNReal.ofReal b := by
  have m : Seamless 𝓜 := ⟨q.planar,q.circles⟩
  have k := h.strip p hw (g := g) ⟨hg,by linarith only [hg,ht]⟩
  have hj := k.route h.pieces (by linarith only [h.time])
  have ht' (t : ℝ) (ht' : t ∈ Icc d (l-d)) : Pin a t s g :=
    ⟨ha,⟨p.positive.le.trans ht'.1,by linarith only [p.endTime.2,ht'.2,p.positive]⟩,
      ⟨h.width.1,h.width.2.trans h.size.2⟩,hg,ht⟩
  exact (p.charge q v hr hc ho ho' hy hw hb he hd hs hs'
    (fun t hh => (ht' t hh).price m hr hR hY hp)).trans (add_le_add
      (mul_le_mul_of_nonneg_left (k.cost hj m hr v hD hs hs' hu hC) bot_le) le_rfl)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Pivot
end
