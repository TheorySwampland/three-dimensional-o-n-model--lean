module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Heat.Board.Pillow.Modes
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Heat.Board.Pillow.Estimate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Heat.Board.Pillow.Ready
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Uniform pressure costs on all four spatial cuts. The shorter
board pays the cost of each opened end. The flat comparison uses
exactly the deleted length, so its volume cancels before choosing
the heat exponent. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Balance.Heat.Board.Pillow

open Filter Pressure Real
open Pressure.Thermal.Pillow (four)
open Scaling.Equator.Loop.Time.Light.Slab
open scoped Matrix.Norms.L2Operator Classical

set_option synthInstance.maxSize 2048

variable {K C B u ε s : ℝ} {m R : ℕ+}

private theorem time_budget {n : ℕ} {d a b c L : ℕ+} {k : Mask}
    (hK : 0 ≤ K) (hC : 0 < C) (hu : u ≤ 1) (he : u ≤ ε / 4) (hε : 0 < ε)
    (hr : (m.val:ℝ) ≤ R.val)
    (hp : log (Z n d a b c (2*L) k) - (2*L:ℕ+).val * log (rate n d a b c k) ≤ u*m.val)
    (hm : log (Z n d a b c m k) - m.val * log (rate n d a b c k) ≤ u*m.val) :
    TimePrice n d a b c L m k (K*C+3) R.val ε := by
  have hv : 0 ≤ (m.val : ℝ) := Nat.cast_nonneg _
  have hR : 0 ≤ (R.val : ℝ) := hv.trans hr
  refine ⟨hp.trans ?_,hm.trans ?_⟩
  · have h₁ := mul_le_mul_of_nonneg_right hu hv
    have h₂ := mul_nonneg (mul_nonneg hK hC.le) hR
    linarith only [h₁,h₂,hr,hR]
  · have h₁ := mul_le_mul_of_nonneg_right he hv
    have h₂ := mul_le_mul_of_nonneg_left hr hε.le
    linarith only [h₁,h₂,mul_nonneg hε.le hR]

private theorem Ready.cut (h : Ready K B u m) {t w U V : ℕ+}
    (hK : 0 ≤ K) (ht : (t.val:ℝ) ≤ C*R.val) (hu : u ≤ 1) (he : u ≤ ε/4)
    (hr : (m.val:ℝ) ≤ R.val) (hQ : ∃ q : ℕ, U.val = 4*q ∧ V.val = 2*q)
    (hs : (m.val:ℝ) ≤ V.val*s)
    (hm : Range m B m) (hV : Range m B V) (hT : Range m B t) (hw : Range m B w) :
    ∀ᶠ n in atTop, ∀ {X Y z y : ℝ},
      X = Y + 4*(w.val:ℝ)*V.val →
      |log z - X*t.val*Flat.pressure| ≤ K*t.val+u*m.val →
      |log y - Y*t.val*Flat.pressure| ≤ K*t.val+u*m.val →
      Space.Price n t w m U V z y (K*C+3) R.val s ε := by
  filter_upwards [h.flat V t w hV hT hw,h.flat m t w hm hT hw] with n hshort hmoment X Y z y hX hz hy
  exact heat_budget hK ht hu he hr hQ hs hX hz hy hshort.1 hshort.2.1 hmoment.2.2

set_option maxHeartbeats 1600000 in
theorem Ready.modes (h : Ready K B u m) (hK : 0 ≤ K) (hC : 0 < C) (hs : 0 < s)
    (hε : 0 < ε) (hu : u ≤ 1) (he : u ≤ ε/4)
    (hr : 2*m.val ≤ R.val) (hm : (m.val:ℝ) ≤ (R.val:ℝ)/2*s) (hB : 4*C*R.val ≤ B*m.val)
    (d a b c t L : ℕ+) (g : ℕ) (hd : R ≤ d) (hD : d.val ≤ C*R.val)
    (ha : R ≤ a) (hA : a.val ≤ C*R.val) (hb : R ≤ b) (hb' : b.val ≤ C*R.val)
    (hc : R ≤ c) (hc' : c.val ≤ C*R.val) (ht : R ≤ t) (ht' : t.val ≤ C*R.val)
    (da : 8 ∣ a.val) (db : 8 ∣ b.val) (dc : 8 ∣ c.val)
    (htg : t.val = 2*L.val+2*g) (hl : R ≤ L) (hg : R.val ≤ g) :
    ∀ᶠ n in atTop,
      Heat.Faces (Thermal.Joint.Four.inside d a b c L.val g n t) (K*C+3) R.val s ε ∧
      Heat.Faces (Thermal.Joint.Four.outside d a b c L.val g n t) (K*C+3) R.val s ε := by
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
    h.cut hK ht' hu he hmR hqw sw rm rw' rt rd₂,
    h.cut hK ht' hu he hmR hqw sw rm rw' rt ra₂,
    h.cut hK ht' hu he hmR hqx sx rm rx rt rda,
    h.cut hK ht' hu he hmR hqv sv rm rv rt rbc] with
    n full row gap col active moment pi pb pg pc
  refine ⟨inner_modes d a b c t L m g n w htg hs sg (by positivity) (by positivity)
    (time_budget hK hC hu he hε hmR active.1.2 moment.1.2) ?_,
    outer_modes d a b c t L m g n v w x htg hs sg
      (time_budget hK hC hu he hε hmR active.2.2 moment.2.2) ?_ ?_ ?_⟩
  · exact pi (inner_cut d a b c w hw) full.1.1 row.1.1
  · exact pb (band_cut d a b c w hw) full.2.1 row.2.1
  · exact pg (gap_cut d a b c x hx) full.2.1 gap.2.1
  · exact pc (column_cut d a b c v hv) full.2.1 col.2.1

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Balance.Heat.Board.Pillow
