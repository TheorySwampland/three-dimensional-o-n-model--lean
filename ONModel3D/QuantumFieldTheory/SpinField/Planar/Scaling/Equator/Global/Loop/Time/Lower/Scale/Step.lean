module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Scale.Budget
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Scale.Physical
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Contact.Arm.Stage
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Rectangle.Enlargement
public import UniqueCFT.Conformal.Strict.Result
import Mathlib.Tactic.Positivity

/-! Realize the moving-radius test at one step using the actual pressure and the straight contact. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower

namespace Scale

open Set Real Filter MeasureTheory StatisticalMechanics
open UniqueCFT.Geometry.Wedge
open UniqueCFT.Modular.Inclusion
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep UniqueCFT.Entropy.Pulse
open NonGaussian (betaChi)
open scoped ENNReal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {t : ℕ → ℝ} {V : Filter Light.Index} {U : Ultrafilter ℕ}
    {ν : ProbabilityMeasure (SpinConfiguration 2)}

open PulseWord.Algebra
open UniqueCFT.Entropy.FiniteArm (FiniteContact)

variable [TopologicalSpace.SeparableSpace H] [V.NeBot] {K : Kinematics G}
    {D : CutData K.system} {s h τ k z α Z : ℝ}

private theorem growth (hc : 0 ≤ Z) (ha : 0 < α) {r : ℝ} (hr : 0 < r) (s : ℝ) :
    Z ≤ Z * exp (α*|s|) * (r^α+r^(-α)) := by
  have hb : 1 ≤ r^α+r^(-α) := by
    have hp := rpow_pos_of_pos hr α
    rw [rpow_neg hr.le]
    rcases le_total 1 (r^α) with hu | hu
    · exact hu.trans (le_add_of_nonneg_right (inv_pos.mpr hp).le)
    · exact ((one_le_inv₀ hp).mpr hu).trans (le_add_of_nonneg_left hp.le)
  exact (le_mul_of_one_le_right hc (one_le_exp_iff.mpr (by positivity))).trans
    (le_mul_of_one_le_right (mul_nonneg hc (exp_pos _).le) hb)

theorem WindowData.step (p : WindowData D) (R : RailMotion G.net G.vacuum 1)
    (hν : IsFreeBoundaryState betaChi ν) (ht : Tendsto t U atTop) (hV : V ≤ Light.mesh U)
    (hz : StripLimit (Plane.entropy ν) t U s z) (ha : 0 < α)
    (hP : Pairs G.vacuum (planeNet G.net) (fun i => t i+s) V)
    (hE : Enlargement G.vacuum (planeNet G.net) (fun i => t i+s) V)
    (hZ : 0 ≤ Z) (hb : ProbePrice G Z) (hf : FiniteContact G.net G.vacuum 1)
    (hg : ∀ w, GoodTube (planeNet G.net) 1 (duration h w)) (σ : Speed 1 h τ k) :
    AtStep G.vacuum G.net α z (Pressure.Budget.weight * Z * exp (α*|s|)) σ := by
  let v := vacuum p.unit
  let d := p.schedule v R
  have hq := p.fixed_quote v d hZ hb
  let u := R.frames K.system h τ k
  have ht' := path_tests (S := K.system) p.unit G.locality p.planar p.rigid
    p.horizontal p.propagate σ
  have c : DiskSeam u 1 := seam D p.planar p.propagate p.horizontal p.annular p.cover
    (Pressure.Budget.reflection K) R σ (hg []) ht'
  have hj := σ.gluing p.propagate p.cover u
  have hr : (spatialGain G.vacuum).Represents G.vacuum := spatialRepresents p.unit
  have hd : TubeDuality G.net σ := p.toPlatformData.tube_of_split d v hr p.annular p.cover σ R hg
  refine ⟨v,d,_,hq,u,c,R,fun j => growth
    (mul_nonneg Pressure.Budget.weight_pos.le hZ) ha (by positivity) _,?_,hr,hj,hd,?_⟩
  · exact Rectangle.ledger_of_enlargement hν ht hz hV p.planar p.rigid p.boosts hP hE d v hq
  · exact actual_stages D p.toPlatformData p.thin p.split p.cover v R d σ c hf hj hd hg
      (p.local_test v _)

end Scale

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower
end
