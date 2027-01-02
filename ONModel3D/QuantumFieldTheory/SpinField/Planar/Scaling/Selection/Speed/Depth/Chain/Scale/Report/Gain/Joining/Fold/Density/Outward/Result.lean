module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Outward.Forecast
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Outward.Stage
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Positive.Reference
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange.Inputs
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Supply normalized exterior predictions from the same measured sensor, uniformly in both reference positions. The raw price is fixed before the degree and the requested exponential accuracy. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Outward

open Critical Filter Finset Real Reference TreeJet WordJet NonGaussian
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Recovery.Letter
open Recovery.Letter.Restart.Symmetry (Group3)
open Equator.Window.Ramp.Budget.Plan.Scale (State Growth)
open scoped Classical Topology

variable {A X : Type} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    {ν : State} {m c : ℕ} {α H ζ ξ τ : ℝ}
    {K : Channel (width m) (A × Tag.Bits)} {U : ℤ → Expansion ℕ (A × Tag.Bits) X}
    {β : Group3 →* Equiv.Perm (A × Tag.Bits)} {l : Filter ℕ} {N T : ℕ → ℕ}
    {q : ℕ → ℤ → Letters (A × Tag.Bits)} {ψ : RealTest} {e : Tag.Gain}

local notation "mark" => fun i (z : A × Tag.Bits) => ζ * Tag.mark i z

set_option maxHeartbeats 2600000
set_option maxRecDepth 4096

theorem result (hν : IsFreeBoundaryState betaChi ν) (hf : Magnet.Correct ν ψ e ξ τ)
    (hζ : 0 < ζ) (hg : Growth ν α H) (hm : 1 < width m) (hc : Meet.Mixing.Interior K)
    (h : Exchange.Inputs l T K β q U) (hmark : Expense.Marked β mark)
    (hs : Exchange.Sensors ν ψ e ξ τ hc β q l N)
    (ht : ∀ᶠ s in l, T s ≤ N s) :
    ∃ R ≥ (3:ℝ), ∀ c ≥ 1, ∀ k : ℕ, ∀ ε ∈ Set.Ioc (0:ℝ) 1, ∀ D ≥ (0:ℝ),
      ∀ᶠ a in late l T, ∀ x, ‖x‖ ≤ 1 → ∀ d p, ∀ b : Place m c a.2 d p,
        Forecast hc mark (h.baseline a.1 (-(a.2:ℤ))) x k ε R D b := by
  obtain ⟨L₀,hL₀,d₀,_,M,hM,hp⟩ := Relay.Positive.prices hν hf hζ hg hm hc
    h.production h.internal h.respects hmark h.baseline h.consistent h.base
  obtain ⟨Z,hZ,hz⟩ := Expense.marker_bound mark
  let R := max 3 (Expense.exponent H M (2*Z) m)
  have hR : 3 ≤ R := le_max_left ..
  refine ⟨R,hR,?_⟩
  intro c hc₀ k ε hε D hD
  have hc₁ : 1 ≤ 2*c := by omega
  have he : 0 < ((2*c:ℕ):ℝ) := Nat.cast_pos.mpr hc₁
  obtain ⟨w⟩ := Expense.price hg hm (div_pos hε.1 he)
  have hh := stage hc₁ w h.production hc h.respects h.internal k hε.1 (R+D)
  have hv : ∀ᶠ a in late l T, a.2 ≤ T a.1 := by
    rw [late,eventually_inf_principal]
    exact .of_forall fun _ h => h
  have hw : ∀ᶠ j in atTop, w.Late (2*c*j) Z := by
    obtain ⟨r,hr⟩ := eventually_atTop.1 (w.late Z)
    exact eventually_atTop.2 ⟨r,fun j hj => hr _ (hj.trans (Nat.le_mul_of_pos_left j hc₁))⟩
  filter_upwards [hh,hp k ε hε.1,late_stage.eventually (hs L₀),late_stage.eventually ht,
    hv,late_high.eventually_ge_atTop d₀,late_high.eventually_ge_atTop 1,late_high.eventually hw,
    late_high.eventually (Leaf.absorb hε.1 (2*(w.C*Expense.Record.factor m 1*M)))]
    with a hstage hprice hs ht hv hd hj hw hA x hx d p b
  obtain ⟨L,hL,P,_,_,_,hP⟩ := hs (a.2-1) (by omega)
  rw [Nat.sub_add_cancel (show 1 ≤ a.2 from hj)] at hP
  have hy := hstage (h.baseline _ _) x hx L (hL₀.trans hL) P hP.covariant
    (Expense.table_measured _ x (h.base _ _ _) hP.draw)
  exact forecast b _ (h.consistent _ _) hy hw hmark hZ hz hg hM
    (hprice L hL P hP x hx d (hd.trans b.depth) b.initial)
    (div_mul_cancel₀ _ he.ne') hA (le_max_right ..)
    (by linarith only [hR,hε.2]) (by linarith only [hR,hD])

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Outward
end
