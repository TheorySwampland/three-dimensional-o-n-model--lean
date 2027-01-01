module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.UnitPrice.Screen.Drift
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Direction.Local
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Inward.Screen
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Inward.Endpoint
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Return from narrow positive tests to the signed logarithmic
variation. The two endpoints are retained in the same normalization. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment.UnitPrice.Screen

open Real Set Metric Critical NonGaussian Stress.Fixed MeasureTheory Filter
open Equator.Quiet.Profile (Primitive)
open Equator.Quiet.Profile.Insertion (Frame cut cut_smooth cut_compact CompactSource)
open Equator.Quiet.Profile.Insertion.Frame (Shell)
open QFTInfra.Foundation (Point)
open Source.Lattice (Window)
open Source.Insertion (driveTest)
open Moment.Trial (Tails Envelope schedule)
open Moment.Guard (Scope)
open scoped Topology

variable {ν : Construction.Mesh.Grid.Law}
    {F : Frame} {w : Window} {f g b ω : Point 2 → ℝ} {x c y : Point 2}
    {J : Site → ℝ} {i : Fin 3} {M a q p D l B C K X U E A H V Y L R d t β σ α ρ m e : ℝ}
    {G : Primitive.Control} {S : Shell F.ν B G} {n j P k : ℕ}
variable {S₀ : LatticeFamily} {p₀ : RealTest}
    {hν : IsFreeBoundaryState betaChi ν} {hS : IsRawField S₀} {hp : p₀ ≠ 0}
    {O : Set (FieldLaw 2)} {Z W η : ℝ} {N : ℕ}

variable (h : Ready F S w M a q p D l m e A E X K C α β n)
    (u : Range 1 ρ L c x m) (s : Shape 1 ρ L c ω)

def Charge (F : Frame) (w : Window) (a : ℝ) (ω : Point 2 → ℝ) (x : Point 2)
    (J : Site → ℝ) (i : Fin 3) (V : ℝ) :=
  Test.Checks (derivative F w a (profile F w ω) ω J i) x V ∧
    ∀ b, Test 1 x b → |endpoint F w a (profile F w ω) ω b J i| ≤ V

theorem bound (hj : Suitable F 1 c J) : ∀ z, |J z| ≤ 1 :=
  hj.elim (fun h => h.bound) (fun h z => (h z).trans (min_le_left ..))

theorem Charge.mono (hc : Charge F w a ω x J i V) (hv : V ≤ H) :
    Charge F w a ω x J i H :=
  ⟨fun g hg hn hb => (hc.1 g hg hn hb).trans hv,fun g hg => (hc.2 g hg).trans hv⟩

def Conversion (A Y : ℝ) :=
  ∀ {F : Frame} {w : Window} {B : ℝ} {G : Primitive.Control} {S : Shell F.ν B G}
    {M a q p D l m e E X K C α β ρ L V : ℝ} {n : ℕ}
    {c x : Point 2} {ω g : Point 2 → ℝ} {J : Site → ℝ} {i : Fin 3},
    Ready F S w M a q p D l m e A E X K C α β n → Range 1 ρ L c x m →
    Shape 1 ρ L c ω → Test 1 x g → 0 ≤ V → Charge F w a ω x J i V →
      |readWeighted F w ω g J i| ≤ Y*a^2*V

theorem conversion (hA : 1 ≤ A) : ∃ Y ≥ (1:ℝ), Conversion A Y := by
  obtain ⟨Y,hY,hc⟩ := derivative_bound
  have hp := zero_lt_one.trans_le hY
  have ht := Chart.tariff_pos hA
  refine ⟨Y*Chart.tariff A+1,le_add_of_nonneg_left (by positivity),?_⟩
  intro F w B G S M a q p D l m e E X K C α β ρ L V n c x ω g J i h u s hg hv he
  obtain ⟨j,hj,hd⟩ := Chart.drive_test h.optics s u hg h.packet.test
  have hr := u.unit.1
  have hx := Chart.tail_mem u.size c x
  have hm := (Chart.positive h.optics s u h.packet.test).toCompactSource
  have hf := zero_lt_one.trans_le h.packet.test
  have ho : Continuous ω := by simpa only [Chart.lengths] using s.continuous u
  have hu : Continuous g := regular_continuous (K := 1) fun y z _ => by
    simpa only [one_mul,div_one] using hg.smooth y z
  have hy := unpack (w := w) h.free h.cap h.bounded (cut_smooth _).continuous
    (cut_compact hf) ho hu J i a
  dsimp only at hy
  rw [hd] at hy
  have hk := hc (ω := ω) (w := w) (J := J) (i := i) (a := a)
    (t := Chart.tariff A * ρ^(9/4:ℝ) * Chart.tail L c x)
    h.cap h.bounded hm (show (1:ℝ) ∈ Icc 0 1 from ⟨zero_le_one,le_rfl⟩)
    (mul_nonneg (by positivity) hx.1.le) hv
    (fun g h₁ h₂ h₃ => by dsimp only; rw [one_smul]; exact he.1 g h₁ h₂ h₃) hj
  rw [one_smul] at hk
  rw [smul_smul] at hy
  have hh := mul_le_of_le_one_right (by positivity : 0 ≤ Chart.tariff A * ρ^(9/4:ℝ)) hx.2
  have hb := hh.trans (mul_le_of_le_one_right ht.le
    (rpow_le_one hr.le u.unit.2 (by norm_num)))
  have ha := h.positive
  rw [mul_right_comm _ (a^2),← div_le_iff₀ (by positivity),
    ← abs_of_pos (sq_pos_of_pos ha),← abs_div,hy]
  exact (abs_sub ..).trans ((add_le_add (hk.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hb hp.le) hv)) (he.2 g hg)).trans_eq (by ring))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment.UnitPrice.Screen
end
