module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Table.Annulus
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Latitude.Value
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Form.Region
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Corner.Shape.Turn
import Mathlib.Analysis.Normed.Module.Ball.Pointwise
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! On the placed net the relative entropy of an arc depends only on
its angular length. The vacuum reading is independent of the scale. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Table

open Filter MeasureTheory Real Set
open Loop (patch latitude Weight)
open UniqueCFT.Geometry (angleWidth angleWidth_pos)
open scoped Topology

variable {a b c h θ r κ : ℝ} {n k l : ℕ}

open Metric
open Corner.Shape (radius radius_pos radius_strict)
open Latitude (widths belt)
open Physical (core hull thickness)
open UniqueCFT.Entropy.Sweep (magnify)
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Entropy.PulseWord.Algebra
open UniqueCFT.Modular.Inclusion (Ground)
open scoped Pointwise

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {x : H} {ξ : ℝ → H} {T : ℝ} {z : ℝ × ℝ}

open Corner (Rotations Polar rotateSphere)
open Corner.Shape (reading_fixed)
open Latitude (tubeCost)
open Physical (arc)
open UniqueCFT.Entropy.Sweep.ArcLoop (overlap_union rotated)
local notation "R" => Corner.Mix.reading

def net (G : Ground H) (z : ℝ × ℝ) := placed (planeNet G.net) (orbit z)

def arcCost (G : Ground H) (x : H) (z : ℝ × ℝ) (u : ℝ) := tubeCost G x z.1 z.2 u

theorem turn (hg : Rotations G ξ) (hz : z ∈ patch) (T : ℝ) (p : Circle)
    {A : Set ℂ} (ho : IsOpen A) (hb : Bornology.IsBounded A) :
    R (net G z (rotation p ⁻¹' A)) (ξ T) G.vacuum = R (net G z A) (ξ T) G.vacuum := by
  let a := Circle.exp (Complex.arg p / 2)
  have ha : a*a = p := by unfold a; rw [← Circle.exp_add,add_halves,Circle.exp_arg]
  obtain ⟨U,hU,hx,hu⟩ := hg a 0 (by simp)
  have he : rotateSphere a 0 = rotation p := funext fun w => by
    rw [Corner.Shape.spin_zero,ha,rotation_apply]
  let s := orbit z
  have hs : 0 < s := orbit_pos hz
  have hi : rotateSphere a 0 '' (s • (rotation p ⁻¹' A)) = s • A := by
    rw [he]
    have hh : s • (rotation p ⁻¹' A) = rotation p ⁻¹' (s • A) := by
      ext w
      rw [mem_smul_set_iff_inv_smul_mem₀ hs.ne',mem_preimage,mem_preimage,
        mem_smul_set_iff_inv_smul_mem₀ hs.ne',map_smul]
    rw [hh,image_preimage_eq _ (rotation p).surjective]
  have hc := hb.smul₀ s
  have hh := hu _ ((ho.preimage (rotation p).continuous).smul₀ hs.ne')
    (((rotation p).isometry.antilipschitzWith.isBounded_preimage hb).smul₀ s) (hi.symm ▸ hc) (by simp)
  rw [hi] at hh
  change R (planeNet G.net (s • (rotation p ⁻¹' A))) _ _ = R (planeNet G.net (s • A)) _ _
  rw [← hh,reading_fixed U (hx T) hU]

theorem cost (hg : Rotations G ξ) (hz : z ∈ patch) (T u v : ℝ) :
    R (net G z (arc u v (Loop.Ratio.radius z))) (ξ T) G.vacuum =
      arcCost G (ξ T) z (v-u) := by
  let κ := Loop.Ratio.radius z
  have he : rotation (Circle.exp u) ⁻¹' (arc u v κ) = arc 0 (v-u) κ := by
    ext w
    have hh := rotated 1 (thickness κ) 0 (v-u) u w
    rw [add_zero,show u+(v-u) = v by ring] at hh
    exact hh.symm
  have hi := turn hg hz T (Circle.exp u) ((Physical.arc_nested u v).opened (ratio_mem hz))
    (((Physical.arc_nested u v).window (ratio_mem hz)).bounded)
  rw [show rotation (Circle.exp u) ⁻¹' arc u v (Loop.Ratio.radius z) = arc 0 (v-u) κ from he] at hi
  exact hi.symm

open UniqueCFT.Geometry.Wedge (Motion conjugate conjugate_commutant)
open UniqueCFT.Entropy.Sweep (PlanarMap)
open Physical (north south first last poleValue increment)
variable {Ω : H} {M : Set ℂ → VonNeumannAlgebra H} {s : ℝ} {A B : Set ℂ}

private theorem conjugates (hs : 0 < s) (hm : PlanarMap Ω M M (fun z => s • z)) :
    ∃ U : Motion H, U Ω = Ω ∧ ∀ X : Set ℂ, IsOpen X → Bornology.IsBounded X →
      M X = conjugate U (placed M s X) := by
  obtain ⟨U,hU,hu⟩ := hm
  refine ⟨U,hU,fun X ho hb => ?_⟩
  have he := hu _ (ho.smul₀ hs.ne') (hb.smul₀ s)
  change M ((fun z => s • z) ⁻¹' (fun z => s • z) '' X) = _ at he
  rwa [preimage_image_eq _ (smul_right_injective ℂ hs.ne')] at he

theorem scale_info (hΩ : ‖Ω‖ = 1) (hs : 0 < s) (hm : PlanarMap Ω M M (fun z => s • z))
    (hc : Crossed A B) : info Ω (placed M s) A B = info Ω M A B := by
  obtain ⟨U,hU,hu⟩ := conjugates hs hm
  have h₁ := hu _ (hc.first.inter hc.last) (hc.first_bounded.subset inter_subset_left)
  have h₂ := hu _ (hc.first.sdiff isClosed_closure)
    (hc.first_bounded.subset (sdiff_subset (t := closure B)))
  have h₃ := hu _ (hc.last.sdiff isClosed_closure)
    (hc.last_bounded.subset (sdiff_subset (t := closure A)))
  rw [info,info,Physical.amount,Physical.amount,UniqueCFT.Entropy.Sweep.Curve.charge,
    UniqueCFT.Entropy.Sweep.Curve.charge,h₁,h₂,h₃,← conjugate_join]
  have h := chargeAt_conjugate U hΩ (placed M s (A ∩ B))
    (join (placed M s (A ∩ B)) (placed M s (A \ closure B))) (placed M s (B \ closure A))
  rw [hU] at h
  exact h.symm

theorem scale_ring (hΩ : ‖Ω‖ = 1) (hs : 0 < s) (hm : PlanarMap Ω M M (fun z => s • z)) (κ : ℝ) :
    Physical.ring Ω (placed M s) κ = Physical.ring Ω M κ := by
  obtain ⟨U,hU,hu⟩ := conjugates hs hm
  rw [Physical.ring,Physical.ring,hu (core κ) isOpen_ball isBounded_ball,
    hu (hull κ) isOpen_ball isBounded_ball,conjugate_commutant]
  simpa only [hU] using (mutualInfo_conjugate U hΩ (placed M s (core κ))
    (placed M s (hull κ)).commutant).symm

theorem pole_crossed (hr : κ ∈ Ioo (1:ℝ) 2) :
    Crossed (Physical.outer κ) (Physical.inner κ) :=
  ⟨Physical.outer_nested.opened hr,(Physical.outer_nested.window hr).bounded,
    Physical.inner_nested.opened hr,(Physical.inner_nested.window hr).bounded,
    (Physical.pole_facing hr).1,(Physical.pole_facing hr).2⟩

theorem scale_pole (hΩ : ‖Ω‖ = 1) (hs : 0 < s) (hm : PlanarMap Ω M M (fun z => s • z))
    (hr : κ ∈ Ioo (1:ℝ) 2) :
    poleValue Ω (placed M s) κ = poleValue Ω M κ := by
  have hc := crossed hr 0 (4*angleWidth) (8*angleWidth) (12*angleWidth)
  have hi : mutualInfo Ω (placed M s (north κ)) (placed M s (south κ)) =
      mutualInfo Ω (M (north κ)) (M (south κ)) :=
    Physical.dilate_eq hΩ hs hm hc.first hc.first_bounded hc.last hc.last_bounded
  rw [poleValue,poleValue,hi,scale_ring hΩ hs hm]
  exact congrArg (fun c : ENNReal => mutualInfo Ω (M (north κ)) (M (south κ)) +
    Physical.ring Ω M κ - c.toReal) (scale_info hΩ hs hm (pole_crossed hr))

theorem scale_field (hΩ : ‖Ω‖ = 1) (hs : 0 < s) (hm : PlanarMap Ω M M (fun z => s • z))
    (hr : κ ∈ Ioo (1:ℝ) 2) (n : ℕ) :
    Quiet.field (poleValue Ω (placed M s)) (increment Ω (placed M s)) n κ =
      Quiet.field (poleValue Ω M) (increment Ω M) n κ := by
  have he (k : ℕ) : increment Ω (placed M s) n k κ = increment Ω M n k κ :=
    congrArg ENNReal.toReal (scale_info hΩ hs hm (show Crossed (Physical.first n k κ) (Physical.last n k κ)
      from crossed hr _ _ _ _))
  simp only [Quiet.field,scale_pole hΩ hs hm hr,he]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Table
