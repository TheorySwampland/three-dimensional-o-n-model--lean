module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Local.Axis.Leg
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Higher.Amount
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Maximum.Upper.Level
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Maximum.Upper.Product
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result

/-! A bound for the spin leg, uniform over the inner window and all coordinate flips. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Local

open Critical Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Stress
open Stress.Fixed (Observable IsBoundedObservable)
open Detect (Row)
open NonGaussian (betaChi)
open NonGaussian.Bridge.Arm (readCharge)
open Length.Weak (level level_pos level_sq)
open Heat (cosine)
open Truncate (Strong high high_nonneg)
open Truncate.IR (response shiftedRead)
open QFTInfra.Lattice.MaximalCorrelation renaming translate → moveSpin
open scoped Topology

variable {ν μ : Collision.State} {S : LatticeFamily} {p : RealTest} {hS : IsRawField S}
    {s : Sequence ν} {β C B N δ ε : ℝ} {a b x y z : Site}
    {K R r T n J k : ℕ} {l : Observable → ℝ}

open XY (evaluation)
open Stress.Fixed
open Maximum (leg_move)
open Higher (high_part amount_evaluation)

private theorem subset_move {u : Site} {q : ℕ} (hu : u ∈ box R) (h : R+q ≤ T) :
    move u (box q) ⊆ box T := by
  intro w hw
  obtain ⟨v,hv,rfl⟩ := Finset.mem_map.mp hw
  exact mem_box_norm.mpr ((norm_add_le u v).trans
    ((add_le_add (mem_box_norm.mp hu) (mem_box_norm.mp hv)).trans (by exact_mod_cast h)))

private theorem two_windows (hz : z ∈ box R) (hy : y ∈ box R)
    (hn : 2 ≤ n) (hr : 1 ≤ r) (hr' : r ≤ 4*n) (ht : R+4*n ≤ T)
    (hd : 32*(n:ℝ) ≤ ‖y-z‖) :
    Inside T T ![z,y] ![r,2*n+1] := by
  have h : 2 ≤ (n:ℝ) := by exact_mod_cast hn
  have h' : (r:ℝ) ≤ 4*n := by exact_mod_cast hr'
  constructor
  · intro i _
    constructor
    · fin_cases i <;> simp; omega
    · intro j hij
      have hc : 4*(r:ℝ) + 4*((2*n+1:ℕ):ℝ) + 2 < dist y z := by
        rw [dist_eq_norm]
        push_cast
        linarith only [hd,h,h']
      fin_cases i <;> fin_cases j
      · exact (hij rfl).elim
      · rw [dist_comm]; exact hc
      · rw [add_comm (4*_ : ℝ) (4*_ : ℝ)]; exact hc
      exact (hij rfl).elim
  · intro i
    fin_cases i
    · exact subset_move hz (q := r-1) (by omega)
    · exact subset_move hy (q := 2*n+1-1) (by omega)
  · intro i
    fin_cases i
    · exact subset_move hz (q := r) (by omega)
    · exact subset_move hy (q := 2*n+1) (by omega)
  · intro i
    fin_cases i
    · exact subset_move hz (q := 4*r) (by omega)
    · exact subset_move hy (q := 4*(2*n+1)) (by omega)

theorem leg_price :
    ∃ C > (0:ℝ), ∀ β ∈ Set.Ioc 0 betaChi, ∀ n R T : ℕ, 2 ≤ n → R+4*n ≤ T →
      ∀ l N, 0 ≤ N → Reader β T l → Strong β 128 l T N →
      ∀ z ∈ box R, ∀ y ∈ box R, 32*(n:ℝ) ≤ ‖y-z‖ →
      ∀ r : ℕ, 1 ≤ r → r ≤ 4*n → Reader β r (leg l z y) ∧
        Strong β 128 (leg l z y) r (N*C*level β n) := by
  obtain ⟨A,hA,h⟩ := Higher.pieces
  obtain ⟨H,hH,ha⟩ := Infrared.Endpoint.arm_level Current.bounded_twist
  have hA' := zero_lt_one.trans_le hA
  have hH' := zero_lt_one.trans_le hH
  refine ⟨A^2*H,by positivity,?_⟩
  intro β hβ n R T hn ht l N hN hl hs z hz y hy hd r hr hr'
  have hw := two_windows hz hy hn hr hr' ht hd
  have h₀ : (r:ℝ) ≤ 4*n := by exact_mod_cast hr'
  have hn' : 2 ≤ (n:ℝ) := by exact_mod_cast hn
  refine ⟨leg_reader hl hz (by omega) (by linarith only [h₀,hd,hn']),?_⟩
  intro X hX hx
  let Z := Rigid.part (evaluation (0:Site)) 0
  have hZ := continuous_part (evaluation (0:Site)) 0
  have hz' : DependsOn Z (box (2*n+1) : Set Site) :=
    (local_spin (mem_box_norm.mpr (by rw [norm_zero]; positivity) : (0:Site) ∈ box (2*n+1))).part 0
  have hu := h β ⟨hβ.1.le,hβ.2⟩ T T l N 128 (by decide) (by omega) hN hl hs
    (Fin 2) ![z,y] ![r,2*n+1] ![X,Z] hw (by intro i; fin_cases i; exact hX; exact hZ)
      (by intro i; fin_cases i; exact hx; exact hz')
  simp only [Fin.prod_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one,Z,leg_move] at hu
  have hq : high β 128 Z (2*n+1) ≤ H * level β n :=
    (high_part _ _ _ _).trans ((amount_evaluation hβ.1.le
      (mem_box_norm.mpr (by rw [norm_zero]; positivity) : (0:Site) ∈ box n)).trans (ha β hβ n hn))
  exact hu.trans ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hq hA'.le) (mul_nonneg hA'.le (high_nonneg ..))) hN).trans_eq
      (by ring))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Local
end
