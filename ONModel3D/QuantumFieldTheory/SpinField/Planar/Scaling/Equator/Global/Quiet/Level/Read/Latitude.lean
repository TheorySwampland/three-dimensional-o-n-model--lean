module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Read.Sweep
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Read.Charge
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Physical.Quarter
import Mathlib.Analysis.Normed.Module.Ball.Pointwise

/-! The individual entries of the placed latitude table are measurable
for every unit vector. This includes both exterior information and the
charge with the disconnected annular base. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Read

open Metric Real Set
open Loop (patch)
open Loop.Ratio (radius)
open Physical (Facing north south thickness poleValue)
open UniqueCFT.Entropy.PulseWord.Algebra
open UniqueCFT.Geometry (angleWidth)
open scoped Pointwise

variable {U V : Set ℂ} {s : ℝ}

private theorem scale_facing (h : Facing U V) (hs : 0 < s) : Facing (s • U) (s • V) := by
  obtain ⟨p,q,t,ht,h⟩ := h
  refine ⟨s • p,s • q,‖s‖*t,mul_pos (norm_pos_iff.mpr hs.ne') ht,fun z hz hc hn => ?_⟩
  rw [← smul_sphere' hs.ne',← smul_sphere' hs.ne',← smul_set_union]
  rw [closure_smul₀' hs.ne'] at hc
  simp only [mem_smul_set_iff_inv_smul_mem₀ hs.ne'] at hz hc hn ⊢
  exact h _ hz hc hn

theorem scale_crossed (h : Crossed U V) (hs : 0 < s) : Crossed (s • U) (s • V) :=
  ⟨h.first.smul₀ hs.ne',h.first_bounded.smul₀ s,h.last.smul₀ hs.ne',h.last_bounded.smul₀ s,
    scale_facing h.forth hs,scale_facing h.back hs⟩

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {ξ : H} {M : Set ℂ → VonNeumannAlgebra H}

theorem placed_info (ξ : H) (M : Set ℂ → VonNeumannAlgebra H) (hs : 0 < s) (U V : Set ℂ) :
    info ξ (placed M s) U V = info ξ M (s • U) (s • V) := by
  have he (A : Set ℂ) : placed M s A = M (s • A) := rfl
  simp only [info,Physical.amount,UniqueCFT.Entropy.Sweep.Curve.charge,he,smul_set_inter₀ hs.ne',
    smul_set_sdiff₀ hs.ne',closure_smul₀' hs.ne']

theorem measurable_quarter (hξ : ‖ξ‖ = 1) (hM : Seamless M) :
    Measurable fun z : patch =>
      mutualInfo ξ (placed M (orbit z) (north (radius z))) (placed M (orbit z) (south (radius z))) := by
  refine (moving_arc 0 (4*angleWidth)).placed.detected.mutual
    (moving_arc (8*angleWidth) (12*angleWidth)).placed.detected hξ hM fun z => ?_
  have hs := (orbit_pos z.property).ne'
  change Disjoint (orbit z • north (radius z)) (orbit z • south (radius z))
  rw [← preimage_smul_inv₀ hs,← preimage_smul_inv₀ hs]
  exact ((Physical.quarter_disjoint (ratio_mem z.property)).mono
    subset_closure subset_closure).preimage _

theorem measurable_ring (hξ : ‖ξ‖ = 1) (hM : Seamless M) :
    Measurable fun z : patch => Physical.ring ξ (placed M (orbit z)) (radius z) := by
  let a (z : patch) := orbit z * (1-thickness (radius z))
  let b (z : patch) := orbit z * (1+thickness (radius z))
  have ha : Continuous a := continuous_orbit.mul (continuous_const.sub continuous_thickness)
  have hb : Continuous b := continuous_orbit.mul (continuous_const.add continuous_thickness)
  have hd : Detected (fun z => ball (0:ℂ) (a z)) :=
    detected_of_open (isOpen_lt (continuous_snd.dist continuous_const) (ha.comp continuous_fst))
      (fun _ => isBounded_ball)
  have he (z : patch) : Physical.ring ξ (placed M (orbit z)) (radius z) =
      mutualInfo ξ (M (ball 0 (b z))).commutant (M (ball 0 (a z))) := by
    have hs := orbit_pos z.property
    have hp (r : ℝ) : placed M (orbit z) (ball 0 r) = M (ball 0 (orbit z*r)) := by
      change M (orbit z • ball 0 r) = _
      rw [smul_ball hs.ne',smul_zero,Real.norm_of_nonneg hs.le]
    have hi := hM.planar.isotone (show ball (0:ℂ) (a z) ⊆ ball 0 (b z) from
      ball_subset_ball (mul_le_mul_of_nonneg_left
        ((sub_le_self _ (Physical.gap_one (ratio_mem z.property)).pos.le).trans
          (le_add_of_nonneg_right (Physical.gap_one (ratio_mem z.property)).pos.le)) hs.le))
    rw [Physical.ring,Physical.core,Physical.hull,hp,hp]
    exact mutual_swap hξ (show Apart (M (ball 0 (a z))) (M (ball 0 (b z))).commutant by
      rw [Apart,VonNeumannAlgebra.commutant_commutant]; exact hi)
  simp only [he]
  exact hd.exterior hξ hM hb.measurable

variable [TopologicalSpace.SeparableSpace H] {F G : patch → Set ℂ}

theorem measurable_placed (hξ : ‖ξ‖ = 1) (hM : Seamless M)
    (hc : ∀ z, Crossed (F z) (G z)) (hf : Moving F) (hg : Moving G) :
    Measurable fun z : patch => info ξ (placed M (orbit z)) (F z) (G z) := by
  have he (z : patch) := placed_info ξ M (orbit_pos z.property) (F z) (G z)
  simp only [he]
  exact measurable_info hξ hM (fun z => scale_crossed (hc z) (orbit_pos z.property))
    hf.placed.detected hg.placed.detected (hf.placed.wing hg.placed)

theorem measurable_slot (hξ : ‖ξ‖ = 1) (hM : Seamless M) (n k : ℕ) :
    Measurable fun z : patch => slot ξ (placed M (orbit z)) n k (radius z) := by
  unfold slot Physical.first Physical.last
  exact measurable_placed hξ hM (fun z => crossed (ratio_mem z.property) ..)
    (moving_arc ..) (moving_arc ..)

theorem measurable_pole (hξ : ‖ξ‖ = 1) (hM : Seamless M) :
    Measurable fun z : patch => poleValue ξ (placed M (orbit z)) (radius z) := by
  refine ((measurable_quarter hξ hM).add (measurable_ring hξ hM)).sub ?_
  have hc (z : patch) : Crossed (Physical.outer (radius z)) (Physical.inner (radius z)) := by
    have hr := ratio_mem z.property
    exact ⟨Physical.outer_nested.opened hr,(Physical.outer_nested.window hr).bounded,
      Physical.inner_nested.opened hr,(Physical.inner_nested.window hr).bounded,
      (Physical.pole_facing hr).1,(Physical.pole_facing hr).2⟩
  exact (measurable_placed hξ hM hc
    ((moving_arc (8*angleWidth) (20*angleWidth)).rotate (Circle.exp (-(π/4))))
    ((moving_arc 0 (12*angleWidth)).rotate (Circle.exp (-(π/4))))).ennreal_toReal

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Read
end
