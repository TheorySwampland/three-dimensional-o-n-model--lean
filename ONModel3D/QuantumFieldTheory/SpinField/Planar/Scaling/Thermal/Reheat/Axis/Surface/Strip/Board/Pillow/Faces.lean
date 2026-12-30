module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Board.Pillow.Modes
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Heat.Board.Pillow.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Heat.Board.Pillow.Estimate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Uniform control of all four heat expansions before fixing the temperature or heat exponent. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Board.Pillow

open Planar.Recovery.Plane.Balance
open Planar.Recovery.Plane.Balance.Heat.Board
open Planar.Recovery.Plane.Balance.Heat.Board.Pillow
open Planar.Recovery.Plane.Pressure.Thermal.Pillow (alternate four gluing)
open Filter StatisticalMechanics Matrix Optimize
open scoped MatrixOrder Matrix.Norms.L2Operator Classical

set_option synthInstance.maxSize 2048

variable (β : Length.Band)

open Real

/-- The inner and outer pillow and every flat periodic section in the same range. -/
structure Ready (K B u : ℝ) (m : ℕ+) : Prop where
  tiles : ∀ d a b c t : ℕ+, Range m B d → Range m B a → Range m B b → Range m B c →
    Range m B t → ∀ᶠ n in atTop,
      (|Real.log (Z β n d a b c t four) - innerArea d a b c*t.val*Strip.Flat.pressure β| ≤ K*t.val+u*m.val ∧
        Real.log (Z β n d a b c t four) - t.val*Real.log (rate β n d a b c four) ≤ u*m.val) ∧
      (|Real.log (Z β n d a b c t fourᶜ) - outerArea d a b c*t.val*Strip.Flat.pressure β| ≤ K*t.val+u*m.val ∧
        Real.log (Z β n d a b c t fourᶜ) - t.val*Real.log (rate β n d a b c fourᶜ) ≤ u*m.val)
  flat : ∀ V T w : ℕ+, Range m B V → Range m B T → Range m B w →
    ∀ᶠ n in atTop,
      |Real.log (Strip.Flat.Z β n V T w) - (T.val : ℝ)*w.val*V.val*Strip.Flat.pressure β| ≤ u*m.val ∧
        0 ≤ Real.log (Strip.Flat.Z β n V T w) - V.val*Real.log ‖Strip.Flat.layer β n T w‖ ∧
        Real.log (Strip.Flat.Z β n V T w) - V.val*Real.log ‖Strip.Flat.layer β n T w‖ ≤ u*m.val

theorem ready : ∃ K : ℝ, 0 ≤ K ∧ ∀ {B u : ℝ}, 0 < B → 0 < u →
    ∀ᶠ m in Cylinder.Shape.widths, ∀ β : Length.Band, Ready β K B u m := by
  obtain ⟨K,hK,htiles⟩ := Strip.Pillow.bound
  refine ⟨K,hK,?_⟩
  intro B u hB hu
  filter_upwards [htiles hB hu, Periodic.periodic hB hu] with m ht hf β
  refine ⟨?_,?_⟩
  · intro d a b c t hd ha hb hc hT
    filter_upwards [ht β d a b c t hd.1 hd.2 ha.1 ha.2 hb.1 hb.2 hc.1 hc.2 hT.1 hT.2] with n hn
    exact ⟨⟨hn.1.1,hn.1.2.2⟩,⟨hn.2.1.1,hn.2.1.2.2⟩⟩
  · intro V T w hV hT hw
    exact hf β V T w hV.1 hT.1 hw.1 hV.2 hT.2 hw.2

theorem heat_budget {n : ℕ} {T w M U V : ℕ+} {K C u r s ε X Y z y : ℝ}
    (hK : 0 ≤ K) (ht : (T.val : ℝ) ≤ C * r) (hu : u ≤ 1) (he : u ≤ ε / 4)
    (hr : (M.val : ℝ) ≤ r) (hQ : ∃ q : ℕ, U.val = 4 * q ∧ V.val = 2 * q)
    (hs : (M.val : ℝ) ≤ V.val * s) (hX : X = Y + 4 * (w.val : ℝ) * V.val)
    (hz : |Real.log z - X * T.val * Strip.Flat.pressure β| ≤ K * T.val + u * M.val)
    (hy : |Real.log y - Y * T.val * Strip.Flat.pressure β| ≤ K * T.val + u * M.val)
    (hf : |Real.log (Strip.Flat.Z β n V T w) - (T.val : ℝ) * w.val * V.val * Strip.Flat.pressure β| ≤ u * M.val)
    (hn : 0 ≤ Real.log (Strip.Flat.Z β n V T w) - V.val * Real.log ‖Strip.Flat.layer β n T w‖)
    (hm : Real.log (Strip.Flat.Z β n M T w) - M.val * Real.log ‖Strip.Flat.layer β n T w‖ ≤ u * M.val) :
    Strip.Board.Space.Price β n T w M U V z y (K * C + 3) r s ε := by
  have hM : 0 < (M.val : ℝ) := Nat.cast_pos.mpr M.pos
  have hu₀ : 0 ≤ u := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans hf) hM
  refine ⟨hQ, hs, short_cost hK ht hu hM.le hr hX hz hy hf hn, ?_⟩
  calc
    _ ≤ u * (M.val : ℝ) := hm
    _ ≤ u * r := mul_le_mul_of_nonneg_left hr hu₀
    _ ≤ (ε / 4) * r := mul_le_mul_of_nonneg_right he (hM.le.trans hr)
    _ = ε * r / 4 := by ring

variable {K C B u ε s : ℝ} {m R : ℕ+}

private theorem time_budget {n : ℕ} {d a b c L : ℕ+} {k : Mask}
    (hK : 0 ≤ K) (hC : 0 < C) (hu : u ≤ 1) (he : u ≤ ε / 4) (hε : 0 < ε)
    (hr : (m.val:ℝ) ≤ R.val)
    (hp : log (Z β n d a b c (2*L) k) - (2*L:ℕ+).val * log (rate β n d a b c k) ≤ u*m.val)
    (hm : log (Z β n d a b c m k) - m.val * log (rate β n d a b c k) ≤ u*m.val) :
    TimePrice β n d a b c L m k (K*C+3) R.val ε := by
  have hv : 0 ≤ (m.val : ℝ) := Nat.cast_nonneg _
  have hR : 0 ≤ (R.val : ℝ) := hv.trans hr
  refine ⟨hp.trans ?_,hm.trans ?_⟩
  · have h₁ := mul_le_mul_of_nonneg_right hu hv
    have h₂ := mul_nonneg (mul_nonneg hK hC.le) hR
    linarith only [h₁,h₂,hr,hR]
  · have h₁ := mul_le_mul_of_nonneg_right he hv
    have h₂ := mul_le_mul_of_nonneg_left hr hε.le
    linarith only [h₁,h₂,mul_nonneg hε.le hR]

private theorem Ready.cut (h : Ready β K B u m) {t w U V : ℕ+}
    (hK : 0 ≤ K) (ht : (t.val:ℝ) ≤ C*R.val) (hu : u ≤ 1) (he : u ≤ ε/4)
    (hr : (m.val:ℝ) ≤ R.val) (hQ : ∃ q : ℕ, U.val = 4*q ∧ V.val = 2*q)
    (hs : (m.val:ℝ) ≤ V.val*s)
    (hm : Range m B m) (hV : Range m B V) (hT : Range m B t) (hw : Range m B w) :
    ∀ᶠ n in atTop, ∀ {X Y z y : ℝ},
      X = Y + 4*(w.val:ℝ)*V.val →
      |log z - X*t.val*Strip.Flat.pressure β| ≤ K*t.val+u*m.val →
      |log y - Y*t.val*Strip.Flat.pressure β| ≤ K*t.val+u*m.val →
      Strip.Board.Space.Price β n t w m U V z y (K*C+3) R.val s ε := by
  filter_upwards [h.flat V t w hV hT hw,h.flat m t w hm hT hw] with n hshort hmoment X Y z y hX hz hy
  exact heat_budget β hK ht hu he hr hQ hs hX hz hy hshort.1 hshort.2.1 hmoment.2.2

set_option maxHeartbeats 1600000 in
theorem Ready.modes (h : Ready β K B u m) (hK : 0 ≤ K) (hC : 0 < C) (hs : 0 < s)
    (hε : 0 < ε) (hu : u ≤ 1) (he : u ≤ ε/4)
    (hr : 2*m.val ≤ R.val) (hm : (m.val:ℝ) ≤ (R.val:ℝ)/2*s) (hB : 4*C*R.val ≤ B*m.val)
    (d a b c t L : ℕ+) (g : ℕ) (hd : R ≤ d) (hD : d.val ≤ C*R.val)
    (ha : R ≤ a) (hA : a.val ≤ C*R.val) (hb : R ≤ b) (hb' : b.val ≤ C*R.val)
    (hc : R ≤ c) (hc' : c.val ≤ C*R.val) (ht : R ≤ t) (ht' : t.val ≤ C*R.val)
    (da : 8 ∣ a.val) (db : 8 ∣ b.val) (dc : 8 ∣ c.val)
    (htg : t.val = 2*L.val+2*g) (hl : R ≤ L) (hg : R.val ≤ g) :
    ∀ᶠ n in atTop,
      Heat.Faces (Strip.Joint.Four.inside β d a b c L.val g n t) (K*C+3) R.val s ε ∧
      Heat.Faces (Strip.Joint.Four.outside β d a b c L.val g n t) (K*C+3) R.val s ε := by
  obtain ⟨v,hv,hqv⟩ := quarter da
  obtain ⟨w,hw,hqw⟩ := quarter db
  obtain ⟨x,hx,hqx⟩ := quarter dc
  obtain ⟨rm,rd,ra,rb,rc,rt,rL,rv,rw',rx,rd₂,ra₂,rda,rbc,sg,sv,sw,sx⟩ :=
    rectangle_range hC hs hr hm hB hd hD ha hA hb hb' hc hc' ht ht' htg hl hg hv hw hx
  have hmR : (m.val:ℝ) ≤ R.val := Nat.cast_le.mpr (by omega)
  filter_upwards [
    h.tiles d a b c t rd ra rb rc rt, h.tiles d a w c t rd ra rw' rc rt,
    h.tiles d a b x t rd ra rb rx rt, h.tiles d v b c t rd rv rb rc rt,
    h.tiles d a b c (2*L) rd ra rb rc rL, h.tiles d a b c m rd ra rb rc rm,
    Ready.cut β h hK ht' hu he hmR hqw sw rm rw' rt rd₂,
    Ready.cut β h hK ht' hu he hmR hqw sw rm rw' rt ra₂,
    Ready.cut β h hK ht' hu he hmR hqx sx rm rx rt rda,
    Ready.cut β h hK ht' hu he hmR hqv sv rm rv rt rbc] with
    n full row gap col active moment pi pb pg pc
  refine ⟨inner_modes β d a b c t L m g n w htg hs sg (by positivity) (by positivity)
    (time_budget β hK hC hu he hε hmR active.1.2 moment.1.2) ?_,
    outer_modes β d a b c t L m g n v w x htg hs sg
      (time_budget β hK hC hu he hε hmR active.2.2 moment.2.2) ?_ ?_ ?_⟩
  · exact pi (inner_cut d a b c w hw) full.1.1 row.1.1
  · exact pb (band_cut d a b c w hw) full.2.1 row.2.1
  · exact pg (gap_cut d a b c x hx) full.2.1 gap.2.1
  · exact pc (column_cut d a b c v hv) full.2.1 col.2.1

theorem faces {C : ℝ} (hC : 0 < C) :
    ∃ K ≥ (0:ℝ), ∀ {ε s : ℝ}, 0 < ε → 0 < s →
    ∀ᶠ R in Cylinder.Shape.widths, ∀ (β : Length.Band) (d a b c t : ℕ+) (L g : ℕ),
      R ≤ d → d.val ≤ C*R.val → R ≤ a → a.val ≤ C*R.val →
      R ≤ b → b.val ≤ C*R.val → R ≤ c → c.val ≤ C*R.val →
      R ≤ t → t.val ≤ C*R.val →
      8 ∣ d.val → 8 ∣ a.val → 8 ∣ b.val → 8 ∣ c.val →
      t.val = 2*L+2*g → R.val ≤ L → R.val ≤ g →
    ∀ᶠ n in atTop,
      Heat.Faces (Strip.Joint.Four.inside β d a b c L g n t) K R.val s ε ∧
      Heat.Faces (Strip.Joint.Four.outside β d a b c L g n t) K R.val s ε := by
  obtain ⟨K,hK,h⟩ := ready
  refine ⟨K*C+3,by positivity,?_⟩
  intro ε s hε hs
  obtain ⟨B,hB,hscale⟩ := comparison hC hs
  have hu : 0 < min 1 (ε/4) := lt_min zero_lt_one (by positivity)
  filter_upwards [hscale (h hB hu)] with R hR β d a b c t L g hd hD ha hA hb hb' hc hc'
    ht ht' _ da db dc htg hl hg
  obtain ⟨m,hr,hm,hB',hQ⟩ := hR
  let l : ℕ+ := ⟨L,R.pos.trans_le hl⟩
  exact Ready.modes β (hQ β) hK hC hs hε (min_le_left _ _) (min_le_right _ _)
    hr hm hB' d a b c t l g hd hD ha hA hb hb' hc hc' ht ht' da db dc htg hl hg

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Board.Pillow
end
