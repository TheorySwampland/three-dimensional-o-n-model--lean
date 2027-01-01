module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Transport.Ward.Fubini
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Lattice.Cell
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! One fixed marked Gibbs test is used before and after the change
of order. Finite sums may be interchanged with both integrations. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Transport.Ward

open Critical NonGaussian Filter MeasureTheory StatisticalMechanics Real Set
open Stress.Fixed
open QFTInfra.Foundation (Point)
open QFTInfra.LatticeMaximalCorrelation (shift)
open Insertion (Frame PositiveSource CompactSource cut cut_mem cut_one cut_zero)
open Rigid.Special.Source.Insertion (bulk cov)
open scoped Topology

variable {F : Frame} {a : Velocity} {x y o : Point 2} {i : Fin 3}
    {f ω : Point 2 → ℝ} {B L D u v r M K H : ℝ}

open Equator.Quiet.Profile.Price (Paid)
open QFTInfra.LatticeMaximalCorrelation (shift_sub)
open Selection.Observation.Estimate.Discrete (Raw)
open Equator.Window.Ramp.Budget.Plan.Scale (State)
open Rigid.Special.Source.Insertion (point_bounded)

variable {ν : State}
    {U : Raw} {z : Site} {d b e A : ℝ} {X Y : Observable}

open Rigid.Special.Source.Insertion (mean_smul mean_sub mean_add Density)
open Rigid.Special.Source.Lattice (siteAt site_measurable cell_change)
variable {Z : Observable} {ι : Type} {S T : Point 2 → Observable}

structure Test (F : Frame) (f : Point 2 → ℝ) (X : Observable) : Prop where
  mark : IsBoundedObservable X
  weight : IsBoundedObservable (F.weight f)

def read (F : Frame) (f : Point 2 → ℝ) (X Y : Observable) := F.mean f (Y*X)

theorem read_smul (F : Frame) (f : Point 2 → ℝ) (X Y : Observable) (b : ℝ) :
    read F f X (b • Y) = b * read F f X Y := by
  rw [read,smul_mul_assoc,mean_smul,read]

theorem read_zero (F : Frame) (f : Point 2 → ℝ) (X : Observable) :
    read F f X 0 = 0 := by simpa using read_smul F f X 0 0

theorem Test.add (h : Test F f X) (hy : IsBoundedObservable Y) (hz : IsBoundedObservable Z) :
    read F f X (Y+Z) = read F f X Y + read F f X Z := by
  rw [read,add_mul,mean_add (X := Y*X) (Y := Z*X) h.weight (hy.mul h.mark) (hz.mul h.mark),read,read]

theorem Test.sub (h : Test F f X) (hy : IsBoundedObservable Y) (hz : IsBoundedObservable Z) :
    read F f X (Y-Z) = read F f X Y - read F f X Z := by
  rw [read,sub_mul,mean_sub (X := Y*X) (Y := Z*X) h.weight (hy.mul h.mark) (hz.mul h.mark),read,read]

theorem Test.sum (h : Test F f X) (s : Finset ι) {Y : ι → Observable}
    (hy : ∀ i, IsBoundedObservable (Y i)) :
    read F f X (∑ i ∈ s, Y i) = ∑ i ∈ s, read F f X (Y i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [read_zero]
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi,h.add (hy _) (IsBoundedObservable.finsetSum _ hy _),ih]

structure Integral (F : Frame) (f : Point 2 → ℝ) (X : Observable)
    (S : Point 2 → Observable) (Y : Observable) : Prop where
  point : ∀ x, IsBoundedObservable (S x)
  whole : IsBoundedObservable Y
  integrable : Integrable (fun x => read F f X (S x))
  eq : (∫ x, read F f X (S x)) = read F f X Y

theorem Integral.sub (h : Integral F f X S Y) (k : Integral F f X T Z)
    (hx : Test F f X) : Integral F f X (fun x => S x-T x) (Y-Z) := by
  refine ⟨fun x => (h.point x).sub (k.point x),h.whole.sub k.whole,?_,?_⟩
  · simp_rw [fun x => hx.sub (h.point x) (k.point x)]
    exact h.integrable.sub' k.integrable
  simp_rw [fun x => hx.sub (h.point x) (k.point x)]
  rw [integral_sub h.integrable k.integrable,h.eq,k.eq,hx.sub h.whole k.whole]

theorem Integral.sum (h : Test F f X) {S : ι → Point 2 → Observable} {Y : ι → Observable}
    (s : Finset ι) (hs : ∀ i, Integral F f X (S i) (Y i)) :
    Integral F f X (fun x => ∑ i ∈ s, S i x) (∑ i ∈ s, Y i) := by
  refine ⟨fun x => .finsetSum _ (fun i => (hs i).point x) _,
    .finsetSum _ (fun i => (hs i).whole) _,?_,?_⟩
  · simp_rw [fun x => h.sum s (fun i => (hs i).point x)]
    exact integrable_finsetSum _ fun i _ => (hs i).integrable
  simp_rw [fun x => h.sum s (fun i => (hs i).point x)]
  rw [integral_finsetSum _ (fun i _ => (hs i).integrable),h.sum s (fun i => (hs i).whole)]
  exact Finset.sum_congr rfl fun i _ => (hs i).eq

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Transport.Ward
end
