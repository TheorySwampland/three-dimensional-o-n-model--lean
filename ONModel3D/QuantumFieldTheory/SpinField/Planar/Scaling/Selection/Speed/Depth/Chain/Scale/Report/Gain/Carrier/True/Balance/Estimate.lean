module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Ceiling
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Align
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Lift the first moment screening estimate to the full record, then
to any prescribed moment. Only this step changes the exponential rate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Balance

open Finset UniqueCFT.Report Reference StatisticalMechanics
open Recovery.Letter (Word)
open Recovery.Layer.Band.Tree (combine group)
open Tier (Route)
open Meet.Taylor (table)
open Real (log)
open scoped Classical

variable {F C A : Type} [Fintype F] [Fintype C] [Fintype A] {V : Finset Site}

open MeasureTheory

variable {U : Type} [Fintype U]

open Real (exp)

theorem root_decay {k : ℕ} (hk : 0 < k) {M : ℝ} (hM : 0 ≤ M) (d s : ℝ) :
    M * exp (-(d*s)) ≤ ((1+M)*exp (-(d/k*s)))^k := by
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  rw [mul_pow,← Real.exp_natCast_mul,show (k:ℝ) * -(d/k*s) = -(d*s) from by field_simp]
  exact mul_le_mul_of_nonneg_right ((le_add_of_nonneg_left zero_le_one).trans
    (le_self_pow₀ (le_add_of_nonneg_right hM) hk.ne')) (Real.exp_pos _).le

theorem Moment.of_mean {X : Type} [Fintype X] {p : Law X} {k : ℕ} {M D : ℝ} {f : X → ℝ}
    (hk : 0 < k) (hM : 0 ≤ M) (hD : 0 ≤ D) (hb : ∀ x, |f x| ≤ M)
    (h : p.mean (fun x => |f x|) ≤ D^k) : Moment p k ((1+M)*D) f := by
  refine ⟨by positivity,?_⟩
  rw [mul_pow]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h (by positivity))
  rw [← p.mean_const_mul]
  refine p.mean_mono fun x => ?_
  rw [show |f x|^k = |f x|^(k-1)*|f x| by rw [← pow_succ,Nat.sub_add_cancel hk]]
  exact mul_le_mul_of_nonneg_right ((pow_le_pow_left₀ (abs_nonneg _)
    ((hb x).trans (le_add_of_nonneg_left zero_le_one)) _).trans
      (pow_le_pow_right₀ (le_add_of_nonneg_right hM) (Nat.sub_le _ _))) (abs_nonneg _)

theorem Schedule.change_bound {v : Site} {H : Finset Site → ℝ} {B : ℝ}
    (μ : Schedule) (hv : v ∈ V) (h : ∀ S, |H S| ≤ B) : |μ.change V v H| ≤ 2*B := by
  rw [two_mul]
  exact μ.bound hv fun _ _ _ => (abs_sub _ _).trans (add_le_add (h _) (h _))

theorem Schedule.cross_bound {u v : Site} {H : Finset Site → ℝ} {B : ℝ}
    (μ ρ : Schedule) (hu : u ∈ V) (hv : v ∈ V) (h : ∀ S, |H S| ≤ B) :
    |μ.cross ρ V u v H| ≤ 4*B := by
  have e : 4*B = (B+B)+(B+B) := by ring
  rw [e]
  refine μ.bound hu fun _ _ _ => ρ.bound hv fun _ _ _ => ?_
  exact (abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add (h _) (h _)))
    ((abs_sub _ _).trans (add_le_add (h _) (h _))))

def localChange (G : Book F U) (μ : Schedule) (p : Law (↥V → F)) (W : Finset Site)
    (v : Site) (x : ↥V → F × U) := μ.change W v (G V p x W)

variable {N s k : ℕ} {M d B : ℝ} {v : Site} {W : Finset Site} {μ : Schedule}

private theorem stage_screen {p : Law (Word F N)} {K : F → Law C}
    (h : stageScreen μ p K d M) (hw : Window N s v W) :
    (tape p K).mean (fun x => |changeAt (page K) μ p v x - localChange (page K) μ p W v x|) ≤
      M * exp (-(d*s)) := by
  rw [tape_mean]
  simp only [changeAt,page_change]
  exact h s v W hw

variable [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty F] [MeasurableSpace F] [MeasurableSingletonClass F]
    [Nonempty U] [MeasurableSpace U] [MeasurableSingletonClass U]
    {K : F → Law U} {b : U → A} {r : Route A F} {G : Book F U}

theorem Track.screen (t : Track A r K b G) {p : Law (Word F N)}
    (h : routeScreen μ N d M r p) (hw : Window N s v W) :
    (tape p K).mean (fun x => |changeAt G μ p v x - localChange G μ p W v x|) ≤
      r.length * (M * exp (-(d*s))) := by
  induction t with
  | last K =>
    rw [Route.length,Nat.cast_one,one_mul]
    exact stage_screen h hw
  | @next F C U _ _ _ _ _ _ _ _ _ _ _ _ J r K b G _ ih =>
    change stageScreen μ p J d M ∧ routeScreen μ N d M r (p.bind (batch J)) at h
    let f := fun x => |changeAt (page J) μ p v x - localChange (page J) μ p W v x|
    let u := p.bind (batch J)
    let g := fun x => |changeAt G μ u v x - localChange G μ u W v x|
    have he (x : Word (F × C × U) N) :
        |changeAt (prepend J G) μ p v x - localChange (prepend J G) μ p W v x| ≤
          f (front x) + g (Prod.snd ∘ x) := by
      rw [changeAt,localChange,prepend_change,prepend_change,add_sub_add_comm]
      exact abs_add_le _ _
    refine ((tape p (extendBy J K)).mean_mono he).trans ?_
    rw [Law.mean_add,(front_image p J K).mean f,(tail_image p J K).mean g,
      Route.length,Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_comm]
    exact add_le_add (ih h.2) (stage_screen h.1 hw)

theorem Track.local_moment (t : Track A r K b G) {p : Law (Word F N)}
    (h : routeScreen μ N d M r p) (hw : Window N s v W) (hk : 0 < k) (hM : 0 ≤ M)
    (hB : 0 ≤ B) (hb : ∀ x W S, |G (box N) p x W S| ≤ B) :
    Moment (tape p K) k ((1+4*B)*((1+r.length*M)*exp (-(d/k*s))))
      (fun x => changeAt G μ p v x - localChange G μ p W v x) := by
  refine Moment.of_mean hk (by positivity) (by positivity) (fun x => ?_) ?_
  · have hv := hw.2.2.2.1
    have hn := hw.2.2.2.2.1 hv
    exact (abs_sub _ _).trans ((add_le_add (μ.change_bound hn (hb x (box N)))
      (μ.change_bound hv (hb x W))).trans_eq (by ring))
  refine (t.screen h hw).trans ?_
  rw [← mul_assoc]
  exact root_decay hk (by positivity) d s

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Balance
end
