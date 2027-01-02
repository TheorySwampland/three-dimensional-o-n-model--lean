module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Outward.Result
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Trace.Dilate.Price
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Endcap.Template.Leg
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Postpone the sensor choice in the single-leg estimate until the physical layer has been fixed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Endcap.Template

open Critical Filter Finset Real Reference TreeJet WordJet NonGaussian
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Recovery.Letter
open Recovery.Letter.Restart.Symmetry (Group3)
open Equator.Window.Ramp.Budget.Plan.Scale (State Growth)
open Chain.Scale.Report.Gain.Carrier.Tier (Respects)
open Meet.Mixing (mean)
open Density.Outward (Place Forecast)
open scoped Classical Topology

variable {A X : Type} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    {ν : State} {m c : ℕ} {α H ζ ξ τ : ℝ}
    {K : Channel (width m) (A × Tag.Bits)} {U : ℤ → Expansion ℕ (A × Tag.Bits) X}
    {β : Group3 →* Equiv.Perm (A × Tag.Bits)} {l : Filter ℕ} {N T : ℕ → ℕ}
    {q : ℕ → ℤ → Letters (A × Tag.Bits)} {ψ : RealTest} {e : Tag.Gain}

local notation "mark" => fun i (z : A × Tag.Bits) => ζ * Tag.mark i z


set_option maxHeartbeats 3000000 in
set_option maxRecDepth 6144 in
theorem source (hν : IsFreeBoundaryState betaChi ν) (hf : Magnet.Correct ν ψ e ξ τ)
    (hζ : 0 < ζ) (hg : Growth ν α H) (hm : 1 < width m) (hc : Meet.Mixing.Interior K)
    (hp : Production l T K U) (hi : Expense.Internal l T β U) (hr : Respects β K)
    (hmark : Expense.Marked β mark) (hb : ∀ s t, Baseline U s t)
    (hu : ∀ s t, Consistent U s t)
    (hq : ∀ s t S, Profile.base ∘ Profile.test U s t (S := S) = mean (q s t) S) :
    ∃ R ≥ (3:ℝ), ∃ L₀ ≥ 1, ∀ c ≥ 1, ∀ k : ℕ, ∀ ε ∈ Set.Ioc (0:ℝ) 1, ∀ D ≥ (0:ℝ),
      ∀ᶠ z in late l T, ∀ L ≥ L₀, ∀ P : Sensor (A × Tag.Bits) 0 L,
        Exchange.Reads ν ψ e ξ τ β P (q z.1 (-(z.2:ℤ))) →
        ∀ x, ‖x‖ ≤ 1 → ∀ d p, ∀ a : Place m c z.2 d p,
        Forecast hc mark (hb z.1 (-(z.2:ℤ))) x k ε R D a := by
  obtain ⟨L₀,hL₀,d₀,_,M,hM,hprice⟩ :=
    Relay.Positive.prices hν hf hζ hg hm hc hp hi hr hmark hb hu hq
  obtain ⟨Z,hZ,hz⟩ := Expense.marker_bound mark
  let R := max 3 (Expense.exponent H M (2*Z) m)
  have hR : 3 ≤ R := le_max_left ..
  refine ⟨R,hR,L₀,hL₀,?_⟩
  intro c hc₀ k ε hε D hD
  have hc₁ : 1 ≤ 2*c := by omega
  have he : 0 < ((2*c:ℕ):ℝ) := Nat.cast_pos.mpr hc₁
  obtain ⟨w⟩ := Expense.price hg hm (div_pos hε.1 he)
  have hh := Density.Outward.stage hc₁ w hp hc hr hi k hε.1 (R+D)
  have hw : ∀ᶠ j in atTop, w.Late (2*c*j) Z := by
    obtain ⟨r,hr⟩ := eventually_atTop.1 (w.late Z)
    exact eventually_atTop.2 ⟨r,fun j hj => hr _ (hj.trans (Nat.le_mul_of_pos_left j hc₁))⟩
  filter_upwards [hh,hprice k ε hε.1,late_high.eventually_ge_atTop d₀,late_high.eventually hw,
    late_high.eventually (Leaf.absorb hε.1 (2*(w.C*Expense.Record.factor m 1*M)))]
    with z hstage hp' hd hw hA L hL P hP x hx d p a
  have hy := hstage (hb _ _) x hx L (hL₀.trans hL) P hP.covariant
    (Expense.table_measured _ x (hq _ _ _) hP.draw)
  exact Density.Outward.forecast a _ (hu _ _) hy hw hmark hZ hz hg hM
    (hp' L hL P hP x hx d (hd.trans a.depth) a.initial)
    (div_mul_cancel₀ _ he.ne') hA (le_max_right ..)
    (by linarith only [hR,hε.2]) (by linarith only [hR,hD])

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Endcap.Template
end
