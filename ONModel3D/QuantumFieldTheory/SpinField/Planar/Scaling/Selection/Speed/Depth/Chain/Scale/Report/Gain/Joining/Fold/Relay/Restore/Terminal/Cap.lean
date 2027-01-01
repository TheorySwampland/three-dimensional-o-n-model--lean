module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Restore.Terminal.Diameter
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Expense.Price
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Magnet.Uniform
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The odd sensor average loses the magnetic ratio before division by the measured reference pair. The resulting cap is independent of both the starting radius and the arm length. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Restore.Terminal

set_option maxHeartbeats 1400000

open Critical MeasureTheory NonGaussian
open Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Mesh.Root
open Block (width width_pos center)
open Reference Recovery.Letter
open Equator.Window.Ramp.Budget.Plan.Scale (State Growth leg leg_pos)
open Selection.Observation.Estimate
open Real Filter Finset
open scoped Classical Topology

local notation "Ω" => SpinConfiguration 2
variable {ν : State} {hν : IsFreeBoundaryState betaChi ν}
    {m N j d k n L l u D : ℕ} {p x y : Site}
    {a : Signal.Mark} {ρ q r τ R : Spacing}
    {B C M α β δ η K : ℝ}

open StatisticalMechanics
open Stress.Fixed.Gap.Report (Test)
open WallGate.Door (predict)
open Equator.Rigid (axialUnit)
open Equator.Window.Ramp.Budget.Trial.Relay (FirstRate)

variable {A : Type} [Fintype A] {ψ : RealTest} {e : Tag.Gain} {ξ κ W H : ℝ}
    {P : Sensor (A × Tag.Bits) 0 l} {i : Fin 2}

def mass (ν : State) (P : Sensor (A × Tag.Bits) 0 l) (D : ℕ) :=
  Magnet.pair ν (Tag.average P 0) (Tag.average P 0) (D * width l)

def raw (ν : State) (P : Sensor (A × Tag.Bits) 0 l) (D : ℕ) (i : Fin 2) : Observable :=
  (√(mass ν P D))⁻¹ • Tag.average P i

def trueLeg (hν : IsFreeBoundaryState betaChi ν) (q : Spacing) (x : Site) (i : Fin 2) :
    Observable := (axialUnit hν q).val • Magnet.spinAt x i

theorem shifted_zero (n : ℕ) : StatisticalMechanics.move 0 (box n) = box n := by
  ext x
  rw [Block.mem_move_box,sub_zero,mem_box_norm]

theorem updated (hν : IsFreeBoundaryState betaChi ν)
    (hp : Chain.Admissible ν ψ e ξ κ P) (hw : FirstRate ν 0 l (n-1) W)
    (hW : 1 ≤ W) (hl : l ≤ n-1) (i : Fin 2) (σ : Ω) :
    |predict n (Tag.average P i) σ| ≤ 2 * (W * leg ν (n-1) / leg ν l) := by
  have hb := IsBoundedObservable.of_continuous (hp.1.vector.continuous i)
  have hd := hp.1.vector.support i
  rw [← shifted_zero l] at hd
  have hh := Expense.wall_charge hν hl hw hb hd (Single.colors_turn hp.1.vector.toColors i) σ
  rw [shifted_zero] at hh
  have ht : Test (fun σ => |Tag.average P i σ|) 1 :=
    ⟨hb.abs.1,fun σ => (abs_abs _).trans_le (hp.1.marker.bound i σ)⟩
  have hr : gibbsAverage (box (n-1)) (fun σ => |Tag.average P i σ|) σ ≤ 1 :=
    (le_abs_self _).trans (ht.mean (updateLaw betaChi _ σ).toMeasure)
  have h₁ := leg_pos hν l
  have h₂ := leg_pos hν (n-1)
  exact hh.trans (mul_le_of_le_one_right (by positivity) hr)

def cap (W C K M : ℝ) := 2 * (W * (C * (K*2) * M))

theorem capped (hg : Growth ν α C) (hK : 0 < K) (hW : 1 ≤ W)
    (hp : Chain.Admissible ν ψ e ξ κ P) (hw : FirstRate ν 0 l (n-1) W)
    (hl : l ≤ n-1) (hn : 2 ≤ n)
    (hd : 16*n ≤ D*width l) (hu : ((D*width l:ℕ):ℝ) ≤ K*n)
    (hm : 0 < mass ν P D)
    (hs : leg ν (D*width l) ≤ M * √(mass ν P D) * leg ν l) (i : Fin 2) :
    Test (predict n (raw ν P D i)) (cap W C K M) := by
  have hν := hg.free
  have h₁ := leg_pos hν l
  have h₂ := sqrt_pos.mpr hm
  have h₃ := hg.constant_pos
  have h₄ : (n:ℝ) ≤ 2*↑(n-1:ℕ) := by exact_mod_cast (by omega : n ≤ 2*(n-1))
  have h₅ : ((D*width l:ℕ):ℝ) ≤ K*2*↑(n-1:ℕ) := by
    rw [mul_assoc]
    exact hu.trans (mul_le_mul_of_nonneg_left h₄ hK.le)
  have h₆ := (Expense.compare hg (by omega : 1 ≤ n-1) (by omega) h₅).trans
    (mul_le_mul_of_nonneg_left hs (by positivity))
  have hb := (IsBoundedObservable.of_continuous (hp.1.vector.continuous i)).smul
    (√(mass ν P D))⁻¹
  refine ⟨(hb.gibbsAverage _).1, fun σ => ?_⟩
  rw [raw,Magnet.scaled,Pi.smul_apply,smul_eq_mul,abs_mul,abs_of_pos (inv_pos.mpr h₂)]
  refine (mul_le_mul_of_nonneg_left (updated hν hp hw hW hl i σ)
    (inv_pos.mpr h₂).le).trans ?_
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h₆ (zero_le_one.trans hW)) h₁.le)
    (by norm_num : (0:ℝ) ≤ 2)) (inv_pos.mpr h₂).le).trans ?_
  unfold cap
  field_simp
  exact le_of_eq (by ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Restore.Terminal
end
