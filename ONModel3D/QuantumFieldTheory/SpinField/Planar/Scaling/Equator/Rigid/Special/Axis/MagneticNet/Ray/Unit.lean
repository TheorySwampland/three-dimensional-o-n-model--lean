module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet.Ray.Rows
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet.Ray.Slope
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet.Ray.Budget
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Measured
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Contact.Arm.Path
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The disk rate and the marked plateau experiments on a quiet net,
read in units of almost every radius. Both use the same rail schedule,
the same budget and the same saturated arm. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet.Ray

open Set Real Filter MeasureTheory StatisticalMechanics
open UniqueCFT.Geometry.Wedge UniqueCFT.Geometry.Pulse
open UniqueCFT.Modular.Inclusion UniqueCFT.Modular.Table
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep UniqueCFT.Entropy.Pulse
open UniqueCFT.Entropy.PulseWord.Algebra UniqueCFT.Entropy.Pulse.SharedRows
open UniqueCFT.Entropy.FiniteArm (FiniteContact)
open NonGaussian (betaChi)
open Loop.Time Loop.Time.Recovery Loop.Time.Lower Loop.Time.Lower.Scale
open Plane (entropy)

universe u

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H] {G : Ground H} {K : Kinematics G} {D : CutData K.system}
    {h τ k Z g : ℝ}

/-- The matched stages at one speed pass the finite replacement tests. -/
theorem unit_tested (p : WindowData D) (R : RailMotion G.net G.vacuum 1)
    (hf : FiniteContact G.net G.vacuum 1) (hc : ContactBound G.vacuum (planeNet G.net) 1 g)
    (hZ : 0 ≤ Z) (hb : ProbePrice G Z) (σ : Speed 1 h τ k)
    (hg : ∀ w, GoodTube (planeNet G.net) 1 (duration h w)) {n : ℕ}
    (he : UniqueCFT.Geometry.Pulse.Short.fraction n = 1 - 1 * |k|) :
    Tile.Tested (p.schedule (vacuum p.unit) R) (vacuum p.unit) σ := by
  let v := vacuum p.unit
  let d := p.schedule v R
  let u := R.frames K.system h τ k
  have ht := path_tests (S := K.system) p.unit G.locality p.planar p.rigid
    p.horizontal p.propagate σ
  have c : DiskSeam u 1 := seam D p.planar p.propagate p.horizontal p.annular p.cover
    (Pressure.Budget.reflection K) R σ (hg []) ht
  have hj := σ.gluing p.propagate p.cover u
  have hr : (spatialGain G.vacuum).Represents G.vacuum := spatialRepresents p.unit
  have hd : TubeDuality G.net σ := p.toPlatformData.tube_of_split d v hr p.annular p.cover σ R hg
  exact stages_tested (actual_stages D p.toPlatformData p.thin p.split p.cover v R d σ c hf hj hd hg
    (p.local_test v _)) (short_budget p v d hZ hb) hj hd hc he

theorem constant_tests (p : WindowData D) (L : ℝ) (hL : 0 < L) (w : ℝ) (hw : 1 * |w| < 1)
    (i : Bool) : Nonempty (CompactTests G.net (constantArm 1 L w i)) :=
  arm_tests (S := K.system) p.unit G.locality p.planar p.rigid p.horizontal p.propagate
    (b := fun a => w*a) (c := fun a => w*a^2) one_pos hL.le (abs_nonneg _)
    ((mul_comm _ _).trans_lt hw)
    (fun a => by
      convert ((hasDerivAt_id' a).pow 2).const_mul w using 1
      ring)
    (fun x y => by rw [← mul_sub,abs_mul]) (by simp) (by simp) i

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {t : ℕ → ℝ} {V : Filter Light.Index}
    {U : Ultrafilter ℕ} {α p c γ : ℝ}

/-- Almost every radius of a quiet physical net saturates both the disk and the ray comparison. -/
theorem saturated [V.NeBot] (q : Lower.Source G t V) (hq : Calm (entropy ν) α p c γ t)
    (hν : IsFreeBoundaryState betaChi ν) (hU : (U : Filter ℕ) ≤ atTop) (hV : V ≤ Light.mesh U) :
    ∀ᵐ s : ℝ, OpeningRate (Scale.ground G s) 1 ∧ ∃ b : ℝ, 0 < b ∧ b ≤ 1/8 ∧
      ∀ m : ℕ, Nonempty (Marked (Scale.kinematics q.motion s).system 1 (plateau b m)) := by
  have ht : Tendsto t U atTop := hq.late.mono_left hU
  obtain ⟨Z,hZ,hz⟩ := common_price.{u} hν
  have hb := hz q ht hV
  have ha : α ∈ Ioo (0:ℝ) (1/64) := ⟨hq.alpha,hq.slow⟩
  filter_upwards [Contact.finite_control_of_pairs hν hU hV ht q.unit q.planar q.pairs q.enlarged,
    Scale.radii q.outer] with s hs hgood
  obtain ⟨z,hz⟩ := strip_limit hν t U s
  have hn := Scale.straight q.unit q.planar q.rigid (q.circles _ (exp_pos s))
  have hf := hs.2 hn
  have w := Scale.Source.windows q hν ht hV s
  have hcb := contact_bound hq hν hU hz hs.1 hf
  have hlaw := arm_law hq hν hU hz hs.1 q.unit hf hn
  have hw := Pressure.Budget.weight_pos
  have hslope := slope_eq (z := z) (N := G.net) (Ω := G.vacuum) (s := s) ha
    (show 0 ≤ Pressure.Budget.weight * Z * exp (α*|s|) by positivity) hlaw
    fun n hh _ => Scale.trial hh hf fun _ _ => w.step (q.rail s) hν ht hV hz ha.1
      (q.pairs.shift s) (q.enlarged.shift s) hZ (hb s) hf (hgood n) _
  let v := vacuum w.unit
  let d := w.schedule v (q.rail s)
  have hquote := w.fixed_quote v d hZ (hb s)
  have hline : Short.Line d v z := short_line hquote
    (Rectangle.ledger_of_enlargement hν ht hz hV w.planar w.rigid w.boosts
      (q.pairs.shift s) (q.enlarged.shift s) d v hquote)
  have hbudget := short_budget w v d hZ (hb s)
  have htest (n : ℕ) (hn : 0 < n) (j : ℕ) : Tile.Tested d v (speed one_pos hn j) :=
    unit_tested w (q.rail s) hf hcb hZ (hb s) _ (by
      rw [show step j = (1/2:ℝ)^j from (one_div_pow 2 j).symm]
      exact hgood j) (margin one_pos hn)
  exact ⟨opening_of_budget (Pressure.Budget.reflection (Scale.kinematics q.motion s)) one_pos hlaw hslope hbudget hline htest
      (constant_tests w),
    marked_of_budget (Scale.kinematics q.motion s) (Scale.cutData (q.cut hν ht hV) s) (q.rail s) one_pos hlaw hslope
      hbudget hline htest⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet.Ray
