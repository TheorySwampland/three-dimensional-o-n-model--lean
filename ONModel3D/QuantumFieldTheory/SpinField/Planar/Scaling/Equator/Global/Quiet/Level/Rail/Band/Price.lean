module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Rail.Band.Fit
import Mathlib.Analysis.Normed.Module.Ball.Pointwise
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Each horizontal band consists of two local readings, one at
each contact. A fixed measurable bill for each orientation pays
both advances even when their envelope disks overlap. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Rail.Band

open Real Set Biarc Wing Tip
open Loop (patch)
open Refined.Cell (Seam rim_union rim_inter)
open UniqueCFT.Modular.Inclusion (Ground)
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Entropy.PulseWord.Algebra
open scoped ENNReal Pointwise

def duration (w d q : ℝ) := 512*10^6*d*q/w^2

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {ξ : ℝ → H} {x : H} {P V : Set ℂ}
    {e θ r h d q w : ℝ} {B D : ℝ × ℝ → ℝ≥0∞}

local notation "𝓜" => planeNet G.net

theorem remote_open {z : ℝ × ℝ} (hz : z ∈ patch) (h d : ℝ) : IsOpen (remote z h d) :=
  (((Physical.arc_nested _ _).opened (ratio_mem hz)).sdiff isClosed_closure).smul₀ (orbit_pos hz).ne'

theorem Plan.reading (p : Plan e θ r h d q w) (m : Seamless 𝓜)
    (hb : Pays x 𝓜 (4*w) w (duration w d q) (drift d q) e B)
    (hp : IsOpen P) (hv : IsOpen V) (hs : Seam 𝓜 (frontier P))
    (hl : front (θ,r) h d (2*q) ⊆ P) (hi : P ⊆ V) (hu : V ⊆ front (θ,r) h d q)
    (hd : V \ closure P ⊆ p.fresh.disk (2*w)) :
    chargeAt x (𝓜 P) (𝓜 V) (𝓜 (remote (θ,r) h d)) ≤ B (θ,r) := by
  have hh : (θ,r) ∈ patch := ⟨p.angle,p.radius⟩
  have ha : Disjoint V (remote (θ,r) h d) := by
    refine disjoint_left.mpr fun z hz hn => ?_
    obtain ⟨s,ht,he⟩ := (mem_tube_altitude p.angle p.radius).mp (front_tube p.time.1.le (hu hz))
    exact he.not_ge ((remote_altitude p.angle p.radius hn).2 s ht)
  have hf := p.fit hl (hi.trans hu) (show V \ closure P ⊆ front (θ,r) h d q \ P from
    fun _ hz => ⟨hu hz.1,fun h' => hz.2 (subset_closure h')⟩) hd
  have hw : 0 < w := by linarith only [p.length,p.span]
  have he : Frame.width w (duration w d q) = thick d q := by
    unfold Frame.width duration thick
    field_simp
  rw [← he] at hf
  rw [gain_join m hp hv hi hs]
  exact hb _ hh _ _ _ _ _ hp (remote_open hh h d) (hv.sdiff isClosed_closure)
    (disjoint_left.mpr fun _ hz hn => hn.2 (subset_closure hz))
    (ha.mono_left hi) (ha.mono_left sdiff_subset) hf

theorem shell_price (p : Plan 1 θ r h d q w) (m : Seamless 𝓜)
    (hr : Corner.Rotations G ξ) (v : Vacuum x)
    (hb : Pays x 𝓜 (4*w) w (duration w d q) (drift d q) 1 B)
    (hd : Pays x 𝓜 (4*w) w (duration w d q) (drift d q) (-1) D) :
    shell x 𝓜 h d q (θ,r) ≤ B (θ,r)+D (θ,r) := by
  let j : Plan (-1) θ r h d q w := ⟨by norm_num,p.angle,p.radius,p.arc,p.time,p.length,p.span,p.size⟩
  let N := front (θ,r) h d (2*q)
  let U := front (θ,r) h d q
  let V := N ∪ (U ∩ p.fresh.disk (2*w))
  have hh : (θ,r) ∈ patch := ⟨p.angle,p.radius⟩
  have hn : IsOpen N := front_open hh _ _ _
  have hu : IsOpen U := front_open hh _ _ _
  have hv : IsOpen V := hn.union (hu.inter (p.fresh.disk_open _))
  have hs : Seam 𝓜 (frontier N) := front_rim m hr hh _ _ _
  have ht : Seam 𝓜 (frontier V) :=
    rim_union m hs (rim_inter m (front_rim m hr hh _ _ _) (p.fresh.disk_rim m hr _))
  have hi : N ⊆ U := front_anti _ _ _ (by linarith only [p.length] : q ≤ 2*q)
  have h₁ : N ⊆ V := subset_union_left
  have h₂ : V ⊆ U := union_subset hi inter_subset_left
  have ha : Apart (𝓜 U) (𝓜 (remote (θ,r) h d)) :=
    (tube_remote m hh).mono (m.planar.isotone (front_tube p.time.1.le)) le_rfl
  refine (chargeAt_subadditive v.unit ha (m.planar.isotone h₁)
    (m.planar.isotone h₂)).trans (add_le_add
    (p.reading m hb hn hv hs Subset.rfl h₁ h₂ ?_) (j.reading m hd hv hu ht h₁ h₂ Subset.rfl ?_))
  · exact fun _ hz => (hz.1.resolve_left fun hy => hz.2 (subset_closure hy)).2
  intro z hz
  have hg := gain_of_front p.angle p.radius
    (show d ∈ Ioc (0:ℝ) (2*q) from ⟨p.time.1,by linarith only [p.time.2,p.length]⟩)
    (by linarith only [p.span,p.size]) p.arc.1 (front_tube p.time.1.le hz.1)
    (fun h' => hz.2 (subset_closure (h₁ h')))
  have hk : 4*(2*q) ≤ 2*w := by linarith only [p.span,p.length]
  rcases le_total 0 (meridianNormal θ (stereo z)) with hx|hx
  · have hz' : z ∈ p.fresh.disk (2*w) :=
      (hg.near_contact p.sign (by simpa using hx)).trans_le hk
    exact (hz.2 (subset_closure (.inr ⟨hz.1,hz'⟩))).elim
  exact (hg.near_contact j.sign (by simpa using hx)).trans_le hk

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Rail.Band
end
