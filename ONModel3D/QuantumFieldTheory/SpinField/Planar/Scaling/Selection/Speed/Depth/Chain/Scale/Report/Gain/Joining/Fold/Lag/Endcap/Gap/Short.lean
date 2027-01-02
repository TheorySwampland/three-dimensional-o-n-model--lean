module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Endcap.Gap.Terminal
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Use the first annulus directly whenever the distance is insufficient for the full chain of gaps. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Endcap.Gap

open Critical MeasureTheory NonGaussian Filter Finset Real WordJet TreeJet
open Reference (Channel)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos center)
open Recovery.Letter (Sensor)
open Recovery.Letter.Restart (Repeated)
open Relay.Layout (Placed domain)
open scoped Classical Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {m N L j d t k i n₀ : ℕ} {p : Site}
    {A : Type} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {K : Channel (width m) A} {hc : Meet.Mixing.Interior K} {P : Sensor A 0 L}
    {Q : Model (↥(domain m j) → A)} {r η M D E B W : ℝ}

variable {s : ℕ} {ε G Z h R : ℝ}
    {X : (↥(domain m j) → A) → Direction} {I : Type} [Fintype I]
    {Y : Kernel (↥(domain m j) → A) I} {f : I → Direction}
local notation "r₀" => Arm.test ε k s
local notation "η₀" => exp (-demand k G Z B*s)
local notation "H₀" => budget M D k^(k+1)
local notation "V₀" => TreeJet.Layout.inner m (j^N) d p


theorem narrow (hr : 1 ≤ R) (hh : 0 < h)
    (hs : h ≤ (200:ℝ)^(2*(k+1))*R) : 1 ≤ 200*(R/h)^exponent k := by
  have hp := zero_lt_one.trans_le hr
  have he := Real.rpow_le_rpow (div_pos hh hp).le ((div_le_iff₀ hp).mpr hs) (exponent_pos k).le
  rw [exponent,Real.pow_rpow_inv_natCast (by norm_num) (by omega)] at he
  rw [show R/h = (h/R)⁻¹ by rw [inv_div],Real.inv_rpow (by positivity),← div_eq_mul_inv,
    le_div_iff₀ (by positivity),one_mul]
  exact he

theorem gate (hd : (d:ℝ) ≤ R) (hfar : (200:ℝ)^(2*(k+1))*R ≤ h) : 16*(d:ℝ) ≤ h := by
  have h₁ : (16:ℝ) ≤ 200^(2*(k+1)) :=
    (by norm_num : (16:ℝ) ≤ 200).trans (le_self_pow₀ (by norm_num) (by omega))
  exact (mul_le_mul h₁ hd (Nat.cast_nonneg _) (by positivity)).trans hfar

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 4096 in
theorem Context.reach (a : Context ν hc P Q N n₀ k r₀ η₀ M D)
    (hε : 0 < ε) (hG : 0 ≤ G) (hZ : 0 ≤ Z) (hB : 0 ≤ B) (hW : 1 ≤ W)
    (hp : 800*(H₀+1) ≤ exp (ε*s)) (hq : exp (ε*s) ≤ exp s)
    (u : Placed m N j d p) (hd : n₀ ≤ d) (hR : 1 ≤ R) (hsize : (d:ℝ) ≤ R)
    (hgate : 16*(d:ℝ) ≤ h) (hpos : h ≤ exp (G*s))
    (hbox : ‖p‖ + h ≤ Relay.Layout.size m j)
    (hY : Entry.Bundle K j (j*Entry.cost N j) ↑V₀ Y)
    (g : Prediction Q k r₀ ↑V₀ Y X f (exp (B*s)) η₀)
    (hf : ∀ o, testNorm k r₀ (f o) ≤ W) :
    Reaches hc P Q N k p h (exp ((B+2)*s)) (exp (-Z*s))
      (exp (2*ε*s)*W*(R/h)^exponent k) X := by
  by_cases hfar : (200:ℝ)^(2*(k+1))*R ≤ h
  · exact a.terminal hε hG hZ hB hW hp hq u hd hR hsize hfar hpos hbox hY g hf
  have hh : 0 < h := (mul_pos (by norm_num : (0:ℝ) < 16)
    (Nat.cast_pos.mpr (a.threshold.trans hd))).trans_le hgate
  have hs := narrow hR hh (le_of_not_ge hfar)
  have h₀ : 1 ≤ H₀ :=
    one_le_pow₀ ((by norm_num : (1:ℝ) ≤ 6).trans (budget_base a.forward.1 a.factor k))
  have hH := zero_le_one.trans h₀
  have hw := zero_le_one.trans hW
  obtain ⟨v,w,hw',hm⟩ := a.start u (t := 1) le_rfl hY g hf
  rw [Nat.cast_one,inv_one,one_mul] at hm
  have hx : Relay.Trace.Output Q (panel hc P u) k r₀ 1 (X - fun _ => v)
      (3*exp (B*s)) (η₀+η₀*exp (B*s)) (3*W) :=
    ⟨w,hw',by rw [one_mul]; exact hm⟩
  refine ⟨d,hgate,u,v,(hx.unit zero_le_one hε).mono ?_ ?_ ?_⟩
  · exact (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (by positivity) h₀)
      (exp_pos _).le).trans (cap hH hp hq B)
  · exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity))
      (exp_pos _).le).trans (error hG hB hH hp hq k Z)
  have hn := zero_le_one.trans hR
  refine le_trans ?_ (mass hH hW hp (Real.rpow_nonneg (div_nonneg hn hh.le) _) hs)
  rw [one_mul]
  exact mul_le_mul_of_nonneg_left ((le_add_of_nonneg_right zero_le_one).trans
    (le_mul_of_one_le_left (by positivity) h₀)) (exp_pos _).le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Endcap.Gap
end
