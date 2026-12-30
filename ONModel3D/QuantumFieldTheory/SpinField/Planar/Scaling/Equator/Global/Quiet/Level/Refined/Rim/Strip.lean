module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Rim.Height
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Corner.Thin.Reflection
import Mathlib.Tactic.Linarith

/-! A full lower half disk contains a fixed lower box. Its upper
partner contains the corresponding upper box, and the small cap lies
in the thinner aperture between them. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Rim

open Set Metric Filter MeasureTheory Real
open Loop.Time
open UniqueCFT.Entropy.PulseWord.Algebra
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Entropy.Sweep (PlanarMap PlanarRigid)
open UniqueCFT.Geometry.Wedge (Motion conjugate conjugate_commutant)
open UniqueCFT.Geometry.Pulse (above below)
open UniqueCFT.Modular.Inclusion (Ground)
open Strong.Opening (frameCharge)
open scoped ENNReal Topology Pointwise

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {M : Set ℂ → VonNeumannAlgebra H} {Ω : H}
    {τ : ℕ → ℝ} {V : Filter Light.Index} {U : Ultrafilter ℕ}
    {X Y N A B F : Set ℂ} {b c p z : ℂ} {s r t d R : ℝ}

open Corner.Thin (strip fee)

private theorem strip_inside (z : ℂ) {l u : ℝ}
    (hz : z ∈ strip (1/64) l u) (hl : -(1/64) ≤ l) (hu : u ≤ 1/64)
    (hr : 1/16 < r) : z ∈ ball (0:ℂ) r := by
  have hi : |z.im| < 1/64 := abs_lt.mpr ⟨hl.trans_lt hz.2.1,hz.2.2.trans_le hu⟩
  rw [mem_ball_zero_iff]
  linarith only [hi,hz.1,hr,Complex.norm_le_abs_re_add_abs_im z]

theorem Band.strip (h : Band d r t) :
    probe 0 t ⊆ strip (1/128) 0 (3*d) := by
  intro z hz
  have hi := mem_ball_zero_iff.mp hz.2
  have hp := (Complex.abs_re_le_norm z).trans_lt hi
  have hm := (le_abs_self _).trans ((Complex.abs_im_le_norm z).trans hi.le)
  exact ⟨by linarith only [hp,h.outer,h.small],hz.1,hm.trans_lt h.outer⟩

theorem fee_bound (q : Lower.Source G τ V) (h : Band d r t) :
    frameCharge G.vacuum (planeNet G.net) (below 0) (ball 0 r) (probe 0 t) ≤
      fee G (1/128) (1/64) (3*d) := by
  let P := planeNet G.net
  let D := below 0 ∩ ball (0:ℂ) r
  let K := strip (1/64) 0 (1/64)
  let L := strip (1/128) 0 (3*d)
  have h₁ : P (strip (1/64) (-(1/64)) 0) ≤ P D :=
    q.planar.isotone fun z hz => ⟨hz.2.2,strip_inside z hz le_rfl (by norm_num) h.left⟩
  have h₂ : join (P D) (P (ball 0 r)).commutant ≤ (P K).commutant :=
    join_le.mpr ⟨q.planar.locality (disjoint_left.mpr fun _ hz hu => hu.2.1.not_ge (show _ < (0:ℝ) from hz.1).le),
      anti (q.planar.isotone fun z hz => strip_inside z hz (by norm_num) le_rfl h.left)⟩
  have h₃ : Apart (P D) (P L) :=
    q.planar.locality (disjoint_left.mpr fun _ hz hu => hu.2.1.not_ge (show _ < (0:ℝ) from hz.1).le)
  have h₄ : P L ≤ P K := q.planar.isotone fun _ hz =>
    ⟨by linarith only [hz.1],hz.2.1,by linarith only [hz.2.2,h.small]⟩
  rw [fee,← Corner.Thin.strip_negative,← Corner.Thin.strip_positive,
    ← Corner.Thin.strip_positive,frameCharge]
  exact (chargeAt_mono _ _ _ (q.planar.isotone h.strip)).trans
    (chargeAt_le_of_interval q.unit h₁ h₂ h₃ (anti h₄))

theorem centered_fee [TopologicalSpace.SeparableSpace H] (q : Lower.Source G τ V)
    (hg : Corner.Circles G) (hd : 0 < d) (hs : d < 1/1024) :
    ∃ r t : ℝ, Band d r t ∧
      frameCharge G.vacuum (planeNet G.net) (base 0 t) (ball 0 r) (probe 0 t) ≤
        fee G (1/128) (1/64) (3*d) := by
  obtain ⟨r,t,h,he⟩ := select q hg hd hs
  exact ⟨r,t,h,he.trans (fee_bound q h)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Rim
