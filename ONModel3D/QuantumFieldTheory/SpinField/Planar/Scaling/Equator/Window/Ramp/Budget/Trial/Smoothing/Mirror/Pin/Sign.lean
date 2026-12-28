module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Smoothing.Mirror.Pin.Color
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Affinity.Detach
import Mathlib.Tactic.Ring

/-! On a table of fixed amplitudes, the four-sign insertion has
one nonnegative Ising moment in each color. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Smoothing.Mirror.Pin

open MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram LayerBridge.Twist
open Stress.Fixed.Gap.Arm.Uncolored
open ConstructiveQFT.Model.Ising3D.ScalingLimit.FiniteSpin (sign)
open Affinity

open ConstructiveQFT.Model.Ising3D.ScalingLimit.FiniteSpin (numerator_nonneg)
open Critical.AxialComparison (signCount_pos)

variable {V E : Type}

def chart (a : V → Circle) (f g : V → V) : Chart V where
  fst := f
  snd := g
  a := fun i => |XY.re (a i)|
  b := fun i => |XY.im (a i)|
  table := angle a f g
  real u v := funext (angle_re a f g u v)
  imag u v := funext (angle_im a f g u v)

variable [Fintype V] [DecidableEq V] [Fintype E]
    {S T : Finset V} {x y : E → V} {J : E → ℝ}
variable {f g h k : V → V} {i j i' j' : V}

theorem marked_nonneg (hJ : 0 ≤ J) (S T : Finset V) (x y : E → V)
    (a b : V → Circle) (f g h k : V → V) (l m : V → ℕ) :
    0 ≤ marked S T x y J (chart a f g) (chart b h k) l m := by
  have hp := coupling_positive (S := S) (T := T) (x := x) (y := y) hJ
    (a := (chart a f g).a) (b := (chart b h k).a)
    (fun _ => abs_nonneg _) (fun _ => abs_nonneg _)
  have hq := coupling_positive (S := S) (T := T) (x := x) (y := y) hJ
    (a := (chart a f g).b) (b := (chart b h k).b)
    (fun _ => abs_nonneg _) (fun _ => abs_nonneg _)
  unfold marked Orthogonal.pair
  exact integral_nonneg fun _ => mul_nonneg
    (numerator_nonneg _ _ _ (fun e _ => hp.nonneg _ e) _)
    (numerator_nonneg _ _ _ (fun e _ => hq.nonneg _ e) _)

theorem word_nonneg (x y : E → V) (hd : Disjoint S T) (hJ : 0 ≤ J)
    (hf : ∀ i ∈ S, f i ∈ S) (hg : ∀ i ∈ S, g i ∈ S)
    (hh : ∀ i ∈ T, h i ∈ T) (hk : ∀ i ∈ T, k i ∈ T)
    (hi : i ∈ S) (hj : j ∈ S) (hi' : i' ∈ T) (hj' : j' ∈ T) (a b : V → Circle) :
    0 ≤ word S T x y J a b f g h k i j i' j' := by
  let R := outside (S ∪ T) x y J
  have hR : 0 ≤ R := outside_nonneg _ _ _ hJ
  have hl := on_pair (Finset.mem_union_left T hi) (Finset.mem_union_right S hi')
  have hm := on_pair (Finset.mem_union_left T hj) (Finset.mem_union_right S hj')
  have ha : (chart a f g).supported S := ⟨hf,hg⟩
  have hb : (chart b h k).supported T := ⟨hh,hk⟩
  have he := marked_split x y R hd ha hb hl hm
  have hp := mul_nonneg (signCount_pos V).le
    (marked_nonneg hR S T x y a b f g h k (pairLabel i i') (pairLabel j j'))
  refine hp.trans_eq (he.trans ?_)
  unfold word
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ =>
    Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun z _ =>
      congrArg (· * joint S T _ _ _) ?_
  simp only [pairLabel_eval,merge,ite_eq_left hi,ite_eq_left hj,
    ite_eq_right (Finset.disjoint_left.mp hd.symm hi'),
    ite_eq_right (Finset.disjoint_left.mp hd.symm hj')]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Smoothing.Mirror.Pin
end
