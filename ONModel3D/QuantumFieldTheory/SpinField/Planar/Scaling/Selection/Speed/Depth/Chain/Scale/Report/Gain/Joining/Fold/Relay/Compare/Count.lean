module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Report
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Template.Joint
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! Charge a signed terminal menu against its joint report before summing the measured rows. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Compare

open Critical Filter Finset MeasureTheory NonGaussian WordJet PowerSeries TreeJet
open Recovery.Letter (Sensor)
open scoped Classical Topology

attribute [local instance] Panel.finite

variable {A κ : Type} [Fintype A] [Fintype κ]
    {L : ℕ} {V : Finset Site} {S : System (↥V → A) κ}
    {d : Fee κ} {Y : Panel (↥V → A)} {P : Sensor A 0 L}
    {R T : Menu (↥V → A)} {m n : ℕ} {z : Site}
    {K H M δ ε : ℝ} {O : (↥V → A) → Direction}

def total (d : Fee κ) (δ H K : ℝ) := H*((1+δ)*(K*d.u.M₀))

theorem count (hr : R.Bound d.k d.r ε K H) (hd : 0 ≤ δ)
    (hl : ∀ a, Located (R.p a) Y.regionᶜ)
    (ha : ∀ a, S.law.Faithful ((R.p a).join Y.kernel) d.k d.r δ d.η)
    (hp : ∀ f, S.law.fare Y.kernel d.k d.r f ≤ d.u.M₀*Y.charge.mass d.k d.r f) :
    Rated S d Y R.value d.k (total d δ H K) (H*K) := by
  have hk := zero_le_one.trans hr.cap
  have hm := zero_le_one.trans d.u.forward.1
  have hh := (sum_nonneg fun i _ => abs_nonneg (R.w i)).trans hr.total
  refine ⟨le_rfl,by unfold total; positivity,hr.guard hl,?_⟩
  intro f n hn hf
  have hw (a : R.ι) :=
    (Rated.reported (hl a) hk hm (hr.price a) (ha a) hd hp).report_bound f n hn hf
  rw [Menu.value_mul]
  have hpos := Y.charge.mass_pos d.k d.r f
  have hξ := d.positive
  refine (map_sum_le_sum ..).trans (le_trans (sum_le_sum fun a _ => ?_) (le_trans
    (hr.weight (show 0 ≤ (1+δ)*(K*d.u.M₀)*Y.charge.mass d.k d.r f + K*d.ξ by positivity))
    (le_of_eq (by unfold total; ring))))
  exact (map_mul_le_mul ..).trans (mul_le_mul_of_nonneg_left (hw a) (apply_nonneg ..))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Compare
end
