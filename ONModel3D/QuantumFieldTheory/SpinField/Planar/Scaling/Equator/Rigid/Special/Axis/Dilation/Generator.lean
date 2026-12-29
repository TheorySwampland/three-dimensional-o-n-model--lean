module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Dilation.Cone
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The generators of the two light cones on heated local vectors. Reversing
time turns the double cones over the lower tip into those under the upper tip,
so both cones follow from the same readings of the time axis. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Dilation

open UniqueCFT.Diamond.Domain UniqueCFT.Geometry.Wedge
open UniqueCFT.Diamond (LongLine lineReading)
open UniqueCFT.Geometry.Pulse (time position)
open UniqueCFT.Geometry.Cone (AxisHeights)
open UniqueCFT.Entropy.Sector UniqueCFT.Modular
open UniqueCFT.Modular.Inclusion (Ground Kinematics StandardAt)
open UniqueCFT.Modular.Sector (DiskLaw)
open Filter Set
open scoped Topology InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {G : Ground E} {T : Translation E} {R : ℝ → Motion E} {ρ τ r s L : ℝ} {x : E}
    {O : Set Point} {N : ℝ → ℝ → Set Point} {D : Submodule ℂ E}

/-- The modular spaces of a two-parameter family of regions on the time axis. -/
def lineOf (hL : 0 ≤ L) (h : ∀ s a : ℝ, 0 < a → StandardAt (G.net.alg (N s a)) G.vacuum) :
    LongLine E L := fun s a ha =>
  standard (h s a (hL.trans_lt ha)).1 (h s a (hL.trans_lt ha)).2

section Limit

variable {hL : 0 ≤ L} {hst : ∀ s a : ℝ, 0 < a → StandardAt (G.net.alg (N s a)) G.vacuum}
    (hO : IsOpen O) (hin : ∀ a, 0 < a → N 0 a ⊆ O)
    (hcov : ∀ q ∈ O, ∀ a, ‖position q‖ + |time q| < a → q ∈ N 0 a)
    (hd : Dense (D : Set E)) (hc : (lineOf hL hst).Common D) (ha : (lineOf hL hst).Heights D)

private theorem length_limit : Tendsto (fun a : ℝ => max 1 a) atTop atTop :=
  tendsto_atTop_mono (fun _ => le_max_right _ _) tendsto_id

private theorem length_pos (a : ℝ) : 0 < max 1 a := zero_lt_one.trans_le (le_max_left _ _)

include hcov hO in
private theorem limit_core :
    CoreFor (eventual (fun a : ℝ => G.net.alg (N 0 (max 1 a))) atTop) (G.net.alg O) :=
  cone_core hO fun q hq _ h => hcov q hq _ (h.trans_le (le_max_right _ _))

include hO hin hcov hd hc ha

theorem limit_standard (hn : O.Nonempty) : StandardAt (G.net.alg O) G.vacuum := by
  have h := G.cyclic O hO hn
  exact ⟨h, LongLine.cyclic_dual (r := fun a : ℝ => max 1 a) hd hc ha h
    (fun a => (hst 0 _ (length_pos a)).1) (fun a => (hst 0 _ (length_pos a)).2)
    (limit_core hO hcov) (.of_forall fun a => G.net.mono (hin _ (length_pos a)))
    length_limit (fun _ _ => rfl)⟩

theorem limit_generator (h : StandardAt (G.net.alg O) G.vacuum) :
    (lineOf hL hst).InteriorGenerator (flow h) D :=
  LongLine.interior_generator (r := fun a : ℝ => max 1 a) hd hc ha h.1
    (fun a => (hst 0 _ (length_pos a)).1) (fun a => (hst 0 _ (length_pos a)).2)
    (limit_core hO hcov) (.of_forall fun a => G.net.mono (hin _ (length_pos a)))
    length_limit (fun _ _ => rfl) h.2

/-- The cone generator from two double cones with centers at any distance. -/
theorem limit_energy (h : StandardAt (G.net.alg O) G.vacuum) (hr : L < 2*r) (hs : 0 < s)
    (hx : x ∈ D) :
    x ∈ (flow h).generatorDomain ∧ energy (flow h) x =
      (r/(2*s)) • (energy (group (lineOf hL hst (s-r) (2*r) hr)) x -
        energy (group (lineOf hL hst (-s-r) (2*r) hr)) x) := by
  have hg := (limit_generator hO hin hcov hd hc ha h).energy_eq hr hx
  exact ⟨hg.1, hg.2.trans (difference_scale hd hc ha hr hs hx)⟩

end Limit

namespace Space

variable (S : Space G T R) (K : Kinematics G)

include S

private theorem domain_tip (hτ : τ ∈ Ioc (0:ℝ) 1) (hx : x ∈ S.orbit ρ τ) (s : ℝ) {a : ℝ}
    (hr : 2*ρ < a) (ha : 0 < a) :
    x ∈ (group (standard (S.tip_standard s ha).1 (S.tip_standard s ha).2)).generatorDomain :=
  S.probe_domain hτ hx (S.tip_fits s hr ha).1 (S.tip_fits s hr ha).2 (S.tip_standard s ha)

theorem lower_common (hρ : 0 ≤ 2*ρ) (hτ : τ ∈ Ioc (0:ℝ) 1) :
    (lineOf (N := tip) hρ fun s _ ha => S.tip_standard s ha).Common (S.orbit ρ τ) :=
  fun s _ ha _ hx => S.domain_tip hτ hx s ha (hρ.trans_lt ha)

theorem upper_common (hρ : 0 ≤ 2*ρ) (hτ : τ ∈ Ioc (0:ℝ) 1) :
    (lineOf (N := fun s a => tip (-s-a) a) hρ fun s a ha =>
      S.tip_standard (-s-a) ha).Common (S.orbit ρ τ) :=
  fun s a ha _ hx => S.domain_tip hτ hx (-s-a) ha (hρ.trans_lt ha)

variable (hD : DiskLaw G) (hP : UniqueCFT.Entropy.Pulse.Propagates G.net)
    (hY : UniqueCFT.Entropy.Sector.Rays G)

include K hD hP hY

theorem lower_heights (hρ : 0 < ρ) (h₀ : 0 ≤ 2*ρ) (hτ : τ ∈ Ioc (0:ℝ) 1) :
    (lineOf (N := tip) h₀ fun s _ ha => S.tip_standard s ha).Heights (S.orbit ρ τ) := by
  intro x hx
  refine ⟨_, _, heights_congr (S.heights K hD hP hY hρ hτ hx) fun s a ha => ?_⟩
  rw [lineReading, dite_eq_left ha]
  exact energy_value (S.tip_standard s (h₀.trans_lt ha)) (S.domain_tip hτ hx s ha (h₀.trans_lt ha))

theorem upper_heights (hρ : 0 < ρ) (h₀ : 0 ≤ 2*ρ) (hτ : τ ∈ Ioc (0:ℝ) 1) :
    (lineOf (N := fun s a => tip (-s-a) a) h₀ fun s a ha =>
      S.tip_standard (-s-a) ha).Heights (S.orbit ρ τ) := by
  intro x hx
  refine ⟨_, _, heights_congr (heights_reverse (S.heights K hD hP hY hρ hτ hx)) fun s a ha => ?_⟩
  rw [lineReading, dite_eq_left ha]
  exact energy_value (S.tip_standard (-s-a) (h₀.trans_lt ha))
    (S.domain_tip hτ hx (-s-a) ha (h₀.trans_lt ha))

omit S K hD hP hY in
private theorem lower_inside (a : ℝ) (ha : 0 < a) : tip 0 a ⊆ forward := fun q hq => by
  have h := ((mem_tip ha q).mp hq).1
  rwa [sub_zero] at h

omit S K hD hP hY in
private theorem lower_cover (q : Point) (hq : q ∈ forward) (a : ℝ)
    (h : ‖position q‖ + |time q| < a) : q ∈ tip 0 a := by
  have hp : 0 < a := lt_of_le_of_lt (by positivity) h
  have hq' : ‖position q‖ < time q := hq
  refine (mem_tip hp q).mpr ⟨by linarith, ?_⟩
  linarith [le_abs_self (time q)]

omit S K hD hP hY in
private theorem upper_inside (a : ℝ) (ha : 0 < a) : tip (-0-a) a ⊆ backward := fun q hq => by
  have h := ((mem_tip ha q).mp hq).2
  change ‖position q‖ < -time q
  linarith

omit S K hD hP hY in
private theorem upper_cover (q : Point) (hq : q ∈ backward) (a : ℝ)
    (h : ‖position q‖ + |time q| < a) : q ∈ tip (-0-a) a := by
  have hp : 0 < a := lt_of_le_of_lt (by positivity) h
  have hq' : ‖position q‖ < -time q := hq
  refine (mem_tip hp q).mpr ⟨?_, by linarith⟩
  linarith [neg_abs_le (time q)]

omit S K hD hP hY in
private theorem forward_nonempty : forward.Nonempty :=
  (vertical_nonempty one_pos).mono fun q hq => ((mem_vertical one_pos q).mp hq).1

omit S K hD hP hY in
private theorem backward_nonempty : backward.Nonempty := by
  obtain ⟨q,hq⟩ := forward_nonempty
  refine ⟨-q, ?_⟩
  have h₁ : position (-q) = -position q := by
    apply Complex.ext <;> simp [position]; ring
  have h₂ : time (-q) = -time q := by simp [time]; ring
  change ‖position (-q)‖ < -time (-q)
  rw [h₁, h₂, norm_neg, neg_neg]
  exact hq

theorem forward_standard : StandardAt (G.net.alg forward) G.vacuum :=
  limit_standard forward_open lower_inside lower_cover (S.orbit_dense one_pos one_pos)
    (S.lower_common (by norm_num) ⟨one_pos,le_rfl⟩)
    (S.lower_heights K hD hP hY one_pos (by norm_num) ⟨one_pos,le_rfl⟩) forward_nonempty

theorem backward_standard : StandardAt (G.net.alg backward) G.vacuum :=
  limit_standard backward_open upper_inside upper_cover (S.orbit_dense one_pos one_pos)
    (S.upper_common (by norm_num) ⟨one_pos,le_rfl⟩)
    (S.upper_heights K hD hP hY one_pos (by norm_num) ⟨one_pos,le_rfl⟩) backward_nonempty

/-- Finite speed of both cones on the heated vectors. -/
theorem probe_speed (hρ : 0 < ρ) (hτ : τ ∈ Ioc (0:ℝ) 1) (hr : ρ < r) (hs : 0 < s)
    (hx : Probe S ρ τ x) (h : StandardAt (G.net.alg (tip (s-r) (2*r))) G.vacuum)
    (k : StandardAt (G.net.alg (tip (-s-r) (2*r))) G.vacuum)
    (h₁ : StandardAt (G.net.alg forward) G.vacuum) (h₂ : StandardAt (G.net.alg backward) G.vacuum) :
    (x ∈ (flow h₁).generatorDomain ∧
      energy (flow h₁) x = (r/(2*s)) • (energy (flow h) x - energy (flow k) x)) ∧
    (x ∈ (flow h₂).generatorDomain ∧
      energy (flow h₂) x = -((r/(2*s)) • (energy (flow h) x - energy (flow k) x))) := by
  have h₀ : 0 ≤ 2*ρ := by linarith
  have hr' : 2*ρ < 2*r := by linarith
  have hd := S.orbit_dense hρ hτ.1
  refine ⟨limit_energy forward_open lower_inside lower_cover hd (S.lower_common h₀ hτ)
    (S.lower_heights K hD hP hY hρ h₀ hτ) h₁ hr' hs hx, ?_⟩
  obtain ⟨hm,he⟩ := limit_energy backward_open upper_inside upper_cover hd (S.upper_common h₀ hτ)
    (S.upper_heights K hD hP hY hρ h₀ hτ) h₂ hr' hs hx
  refine ⟨hm, he.trans ?_⟩
  have hg {b c : ℝ} (hbc : b = c) (hb : StandardAt (G.net.alg (tip b (2*r))) G.vacuum)
      (hc : StandardAt (G.net.alg (tip c (2*r))) G.vacuum) :
      energy (flow hb) x = energy (flow hc) x := by subst hbc; rfl
  have e₁ := hg (show -(s-r)-2*r = -s-r by ring) (S.tip_standard _ (h₀.trans_lt hr')) k
  have e₂ := hg (show -(-s-r)-2*r = s-r by ring) (S.tip_standard _ (h₀.trans_lt hr')) h
  change (r/(2*s)) • (energy (flow (S.tip_standard (-(s-r)-2*r) (h₀.trans_lt hr'))) x -
    energy (flow (S.tip_standard (-(-s-r)-2*r) (h₀.trans_lt hr'))) x) = _
  rw [e₁, e₂, ← smul_neg, neg_sub]

end Space
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Dilation
end
