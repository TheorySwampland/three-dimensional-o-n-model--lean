module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Strong.Hinge.Axial
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Strong.Hinge.Move
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Biarc.Normalize
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! Uniform vacuum comparison at every scale. Rotate the spherical
neighborhood, flatten its true circle, and use two fixed rectangular
windows after dilation. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Strong.Hinge

open Set Real Metric
open Corner (circle flip flip_eq Circles)
open Corner.Thin (strip strip_open strip_negative strip_positive fee)
open Biarc
open Strong.Opening (frameCharge)
open UniqueCFT.Entropy.PulseWord.Algebra
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Modular UniqueCFT.Modular.Inclusion
open scoped ENNReal ComplexConjugate

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {A F Y : Set ℂ} {l w a d : ℝ} {z : ℂ}

local notation "𝓜" => planeNet G.net

open Loop.Time
open Corner (Rotations)

variable {t : ℕ → ℝ} {V : Filter Light.Index} {ξ : ℝ → H}

theorem axial_fee (q : Lower.Source G t V) (qc : Circles G)
    (f : Frame) (h : Display (axial f) a l w ((axial f).disk l) Y)
    (hl : l ∈ Ioc (0:ℝ) (1/200)) (ha : |a| ≤ 11) (hw : 0 < w) (hu : 4*w ≤ l/8) :
    frameCharge G.vacuum 𝓜 (arc (axial f) a) ((axial f).disk l) Y ≤
      fee G (1/100) (1/8) (4*w/l) := by
  have hp := hl.1
  obtain ⟨J,hJ,hq⟩ := flatten_action qc q.motion ha
  have hY := hq _ h.opened (fun z hz => near_chart f hl.2 (h.within hp hz))
  have hD := hq _ ((axial f).disk_open l) (fun _ hz => near_chart f hl.2 hz)
  have hN := hq _ ((arc_open (axial f) a).inter ((axial f).disk_open l))
    (fun _ hz => near_chart f hl.2 hz.2)
  rw [frameCharge,← J.charge_eq q.unit,hJ,J.image_join,J.image_commutant,hY,hD,hN,
    ← fee_scale qc q.unit hp,mul_div_cancel₀ _ hp.ne']
  simp only [fee,mul_one_div,← strip_negative,← strip_positive]
  have hi : strip (l/100) 0 (4*w) ⊆ strip (l/8) 0 (l/8) := by
    intro z hz
    exact ⟨hz.1.trans_le (by linarith only [hp]),hz.2.1,hz.2.2.trans_le hu⟩
  have hm := q.planar
  have hn := hm.locality (lower_disjoint (w := l/8) (d := l/8) f hl.2 ha)
  refine (chargeAt_mono _ _ _ (test_box (G := G) f h hl hw ha)).trans ?_
  exact chargeAt_le_of_interval q.unit (hm.isotone (lower_box f hl ha))
    (join_le.mpr ⟨hn,anti (hm.isotone (upper_box f hl ha))⟩)
    (hn.mono le_rfl (hm.isotone hi)) (anti (hm.isotone hi))

theorem display_fee (q : Lower.Source G t V) (qc : Circles G) (hr : Rotations G ξ)
    {f : Frame} (h : Display f a l w F Y) (hl : l ∈ Ioc (0:ℝ) (1/200))
    (ha : |a| ≤ 11) (hw : 0 < w) (hu : 4*w ≤ l/8) :
    frameCharge G.vacuum 𝓜 (arc f a) F Y ≤ fee G (1/100) (1/8) (4*w/l) := by
  obtain ⟨m⟩ := Frame.move hr h.anchor (axial_ok f) rfl
  obtain ⟨Z,hZ,h'⟩ := h.move ⟨q.planar,q.circles⟩ q.unit m m.vacuum
    ⟨hl.1,hl.2.trans (by norm_num)⟩ (axial_ok f)
  exact h'.trans (axial_fee q qc f hZ hl ha hw hu)

theorem display_scale (q : Lower.Source G t V) (qc : Circles G) (hr : Rotations G ξ)
    {s : ℝ} {f : Frame} (h : Display f a l (l*exp (-(s^16))) F Y)
    (hl : l ∈ Ioc (0:ℝ) (1/200)) (ha : |a| ≤ 11) (hs : 4*exp (-(s^16)) ≤ 1/8) :
    frameCharge G.vacuum 𝓜 (arc f a) F Y ≤ fee G (1/100) (1/8) (4*exp (-(s^16))) := by
  have hp := hl.1
  have he : 4*(l*exp (-(s^16))) ≤ l/8 := by
    linarith only [mul_le_mul_of_nonneg_left hs hp.le]
  refine (display_fee q qc hr h hl ha (mul_pos hp (exp_pos _)) he).trans_eq ?_
  congr 1
  field_simp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Strong.Hinge
