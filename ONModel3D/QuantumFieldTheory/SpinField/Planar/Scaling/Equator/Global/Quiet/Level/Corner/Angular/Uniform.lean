module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Corner.Angular.Angle
import Mathlib.Topology.Compactness.Compact
import Mathlib.Tactic.Linarith

/-! A small rotation sends the entire graph below the first-order
tilted graph with an arbitrary positive margin. The estimate is uniform
over all the base radii of the window, including points near the centre. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Corner.Angular

open Filter Metric Real Set
open scoped Topology ComplexConjugate

variable {a b α β c d r s t h B C K L ε : ℝ} {v z : ℂ}

open Shape (Zone Room Fits angle region continuous_angle angle_zero radius continuousAt_direction)
open UniqueCFT.Entropy.Sweep (direction)

variable {f g : C(Circle, ℝ)}

private theorem local_control (w : Zone a b) (f : C(Circle, ℝ)) (v : ℂ) (hε : 0 < ε) (z : ℂ) :
    ∀ᶠ p : ℝ × ℂ in 𝓝 (0,z), denom v p.1 p.2 ≠ 0 ∧
      (angle (spin v p.1 p.2) < a ∨ p.2 ≠ 0 ∧
        f (direction p.2) + speed v p.1 p.2 <
          (f + tilt v + ContinuousMap.const Circle ε) (direction (spin v p.1 p.2))) := by
  have hs := continuousAt_spin v z
  have hd : ∀ᶠ p : ℝ × ℂ in 𝓝 (0,z), denom v p.1 p.2 ≠ 0 :=
    (continuous_denom v).continuousAt.eventually_ne ((denom_zero v z).trans_ne one_ne_zero)
  by_cases hz : z = 0
  · have ha : angle (spin v 0 z) < a := by rw [spin_zero,hz,angle_zero]; exact w.pos
    filter_upwards [hd,(continuous_angle.continuousAt.comp hs).eventually_lt_const ha] with p hp hu
    exact ⟨hp,Or.inl hu⟩
  let g := f + tilt v + ContinuousMap.const Circle ε
  have hc : ContinuousAt (fun p : ℝ × ℂ => direction p.2) (0,z) :=
    (continuousAt_direction hz).comp_of_eq continuousAt_snd rfl
  have hl : ContinuousAt (fun p : ℝ × ℂ => f (direction p.2) + speed v p.1 p.2) (0,z) :=
    (f.continuous.continuousAt.comp hc).add
      (continuousAt_speed v hz)
  have hu : ContinuousAt (fun p : ℝ × ℂ => g (direction (spin v p.1 p.2))) (0,z) :=
    g.continuous.continuousAt.comp ((continuousAt_direction hz).comp_of_eq hs (spin_zero _ _))
  have he : f (direction z) + speed v 0 z < g (direction (spin v 0 z)) := by
    rw [speed_zero v hz,spin_zero]
    exact lt_add_of_pos_right _ hε
  have hn : ∀ᶠ p : ℝ × ℂ in 𝓝 (0,z), p.2 ≠ 0 := continuousAt_snd.eventually_ne hz
  filter_upwards [hd,hn,hl.eventually_lt hu he] with p hp hn ht
  exact ⟨hp,Or.inr ⟨hn,ht⟩⟩

private theorem uniform {K : Set ℂ} (hK : IsCompact K) {P : ℝ × ℂ → Prop}
    (h : ∀ z ∈ K, ∀ᶠ p in 𝓝 ((0:ℝ),z), P p) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ z ∈ K, P (t,z) := by
  have he : ({0}:Set ℝ) ×ˢ K ⊆ interior {p | P p} := by
    rintro ⟨t,z⟩ ⟨ht,hz⟩
    change t = 0 at ht
    subst t
    exact mem_interior_iff_mem_nhds.mpr (h z hz)
  obtain ⟨U,V,hU,_,hu,hv,hh⟩ := generalized_tube_lemma isCompact_singleton hK isOpen_interior he
  have hm := hU.mem_nhds (hu (mem_singleton (0:ℝ)))
  filter_upwards [mem_nhdsWithin_of_mem_nhds hm] with t ht
  exact fun z hz => interior_subset (hh (show (t,z) ∈ U ×ˢ V from ⟨ht,hv hz⟩))

theorem rotate_subset (w : Room a b α β) (f : C(Circle, ℝ)) (v : ℂ) (hε : 0 < ε) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ r ∈ Ioo α β,
      (∀ z ∈ closure (region a b r (h • f)), denom v h z ≠ 0) ∧
      spin v h '' region a b r (h • f) ⊆
        region a b r (h • (f + tilt v + ContinuousMap.const Circle ε)) := by
  let g := f + tilt v + ContinuousMap.const Circle ε
  have hu := uniform (isCompact_closedBall (0:ℂ) (radius b))
    (fun z _ => local_control w.toZone f v hε z)
  filter_upwards [self_mem_nhdsWithin,w.fit f,w.fit g,hu] with h hh hf hg h₀
  have hp : 0 < h := hh
  intro r hr
  have hk : closure (region a b r (h • f)) ⊆ closedBall 0 (radius b) :=
    closure_minimal ((w.region_subset _ _).trans ball_subset_closedBall) isClosed_closedBall
  refine ⟨fun z hz => (h₀ z (hk hz)).1,?_⟩
  rintro _ ⟨z,hz,rfl⟩
  obtain ⟨hd,ha|⟨hn,he⟩⟩ := h₀ z (hk (subset_closure hz))
  · exact ha.trans_le (w.clip_mem _).1
  have h₁ := hf r hr 0 ⟨le_rfl,hp.le⟩
  have h₂ := hg r hr 0 ⟨le_rfl,hp.le⟩
  rw [add_zero] at h₁ h₂
  refine h₂.mem.mpr ?_
  have hl : angle z < r + h * f (direction z) := h₁.mem.mp hz
  have ht : f (direction z) + speed v h z < g (direction (spin v h z)) := he
  change angle (spin v h z) < r + h * g (direction (spin v h z))
  linarith only [hl,mul_lt_mul_of_pos_left ht hp,speed_eq hn hd]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Corner.Angular
