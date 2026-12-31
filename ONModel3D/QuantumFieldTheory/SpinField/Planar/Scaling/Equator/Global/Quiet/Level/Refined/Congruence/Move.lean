module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Congruence.Joint
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Congruence.Turn
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Congruence.Transport
import Mathlib.Tactic.Linarith

/-! Normalize a physical rotation in the latitude chart.
Surjectivity on the target only uses the inner disk of the
transported window. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Congruence

open Set Metric Real
open Loop.Ratio (radius)
open Refined.Cell (envelope)
open Refined.Latitude (belt widths)
open UniqueCFT.Modular.Inclusion (Ground)
open UniqueCFT.Geometry.Wedge (Motion conjugate)
open UniqueCFT.Entropy.Pulse (planeNet)
open scoped Pointwise

variable {θ r : ℝ} {φ : ℂ → ℂ} {f : Aim → Aim} {p q : Aim} {i : Bool}
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {x : H}

def moved (θ : ℝ) (φ : ℂ → ℂ) (r : ℝ) :=
  normal (Level.orbit (θ,r)) φ '' pattern θ r

structure Move (G : Ground H) (x : H) (θ : ℝ) (φ : ℂ → ℂ) (f : Aim → Aim) : Prop where
  exact : ∀ p z, ‖z‖ ≤ 11 → (f p).height (φ z) = p.height z
  frame : Sleeve (moved θ φ)
  chart : ∀ r ∈ widths, OpenChart (normal (Level.orbit (θ,r)) φ)
  rule : ∀ r ∈ widths, ∃ F, Ruler (envelope (radius (θ,r))) (normal (Level.orbit (θ,r)) φ) F
  action : ∃ U : Motion H, U G.vacuum = G.vacuum ∧ U x = x ∧
    ∀ A : Set ℂ, IsOpen A → A ⊆ ball 0 11 → Bornology.IsBounded (φ '' A) →
      conjugate U (planeNet G.net A) = planeNet G.net (φ '' A)

theorem in_radius (ht : θ ∈ belt) (hr : r ∈ widths) {z : ℂ} (hz : z ∈ pattern θ r) :
    ‖Level.orbit (θ,r) • z‖ < 11 := by
  rw [norm_smul,Real.norm_of_nonneg (orbit_pos (z := (θ,r)) ⟨ht,hr⟩).le]

  have hh := (lt_div_iff₀' (orbit_pos (z := (θ,r)) ⟨ht,hr⟩)).mp (mem_ball_zero_iff.mp hz)
  linarith only [hh,hr.1]

theorem normal_image (φ : ℂ → ℂ) (A : Set ℂ) {k : ℝ} (hk : 0 < k) :
    k • (normal k φ '' A) = φ '' (k • A) := by
  ext z
  constructor
  · rintro ⟨_,⟨a,ha,rfl⟩,rfl⟩
    exact ⟨k • a,⟨a,ha,rfl⟩,(smul_inv_smul₀ hk.ne' _).symm⟩
  rintro ⟨_,⟨a,ha,rfl⟩,rfl⟩
  exact ⟨_,⟨a,ha,rfl⟩,smul_inv_smul₀ hk.ne' _⟩

namespace Move

variable (m : Move G x θ φ f) (ht : θ ∈ belt) (hr : r ∈ widths)
include m ht hr

theorem transport : ∃ U, Transport (Table.net G (θ,r)) x G.vacuum
    (normal (Level.orbit (θ,r)) φ) (pattern θ r) U := by
  obtain ⟨U,hv,hx,hu⟩ := m.action
  refine ⟨U,m.chart r hr,(pattern_sleeve ht).room hr,hx,hv,?_⟩
  intro A ha ho
  let k := Level.orbit (θ,r)
  have hk : 0 < k := orbit_pos (z := (θ,r)) ⟨ht,hr⟩
  change planeNet G.net (k • (normal k φ '' A)) = conjugate U (planeNet G.net (k • A))
  rw [normal_image φ A hk]
  symm
  apply hu _ (ho.smul₀ hk.ne')
  · rintro _ ⟨a,h,rfl⟩
    exact mem_ball_zero_iff.mpr (in_radius ht hr (ha h))
  rw [← normal_image φ A hk]
  exact (isBounded_ball.subset ((image_mono ha).trans (m.frame.outer r hr))).smul₀ _

theorem image (i : Bool) (hp : p.Safe) (hq : q.Safe) (hp' : (f p).Safe) (hq' : (f q).Safe) :
    normal (Level.orbit (θ,r)) φ '' combine i p q θ r = combine i (f p) (f q) θ r := by
  let k := Level.orbit (θ,r)
  have hk : 0 < k := orbit_pos (z := (θ,r)) ⟨ht,hr⟩
  have he (p : Aim) (z : ℂ) (hz : z ∈ pattern θ r) :
      normal k φ z ∈ (f p).cut θ r ↔ z ∈ p.cut θ r := by
    change cos r < (f p).height (k • (k⁻¹ • φ (k • z))) ↔ cos r < p.height (k • z)
    rw [smul_inv_smul₀ hk.ne',m.exact p _ (in_radius ht hr hz).le]
  have hh (z : ℂ) (hz : z ∈ pattern θ r) :
      normal k φ z ∈ combine i (f p) (f q) θ r ↔ z ∈ combine i p q θ r := by
    cases i
    · exact and_congr (he p z hz) (he q z hz)
    exact or_congr (he p z hz) (he q z hz)
  have hs : ball (0:ℂ) 2 ⊆ ball 0 (5/2) := ball_subset_ball (by norm_num)
  ext z
  constructor
  · rintro ⟨a,ha,rfl⟩
    exact (hh a ((pattern_sleeve ht).inner r hr (hs ((geometry i hp hq ht hr).2.1 ha)))).mpr ha
  intro hz
  obtain ⟨a,ha,rfl⟩ := m.frame.inner r hr (hs ((geometry i hp' hq' ht hr).2.1 hz))
  exact ⟨a,(hh a ha).mp hz,rfl⟩

end Move
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Congruence
end
