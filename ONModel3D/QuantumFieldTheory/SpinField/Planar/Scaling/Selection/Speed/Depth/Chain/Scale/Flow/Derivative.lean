module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Gain.Private.Chain
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Seed.Derivative.Integral
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Seed.Derivative.Response

/-! Differentiate the conditional law without assuming that the
moving centers lie on an odd integer grid. Each child contributes
its own velocity before the private array is averaged. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Flow

open Critical Filter MeasureTheory Reference
open Recovery.Layer.Band (Tree)
open Recovery.Layer.Band.Tree (child)
open Recovery.Letter
open Gain.Private (differential differential_deriv)
open UniqueCFT.Report (Law)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open scoped Classical Topology

local notation "Ω" => SpinConfiguration 2
variable {A : Type} [Fintype A] {m N : ℕ}

def drive (K : Site → Word A m → Law A) (P : Site → Law A) (V : Site → A → ℝ) :
    ℕ → Site → A → ℝ
  | 0 => V
  | n+1 => fun i a =>
    differential (fun j => (Tree.push K)^[n] P (child m i j))
      (fun j => drive K P V n (child m i j)) (fun y => (K i y).mass a)

def word (P : Site → Law A) (v : Word A N) :=
  ∏ i : ↥(box N), (P i.val).mass (v i)

def slope (P : Site → Law A) (V : Site → A → ℝ) (v : Word A N) :=
  ∑ i : ↥(box N), (∏ j ∈ Finset.univ.erase i, (P j.val).mass (v j)) * V i.val (v i)

variable (K : Site → Word A m → Law A)

theorem drive_deriv {P : ℝ → Site → Law A} {V : Site → A → ℝ} {t : ℝ}
    (h : ∀ i a, HasDerivAt (fun s => (P s i).mass a) (V i a) t) (n : ℕ) (i : Site) (a : A) :
    HasDerivAt (fun s => ((Tree.push K)^[n] (P s) i).mass a)
      (drive K (P t) V n i a) t := by
  induction n generalizing i a with
  | zero => exact h i a
  | succ n ih =>
    simp only [Function.iterate_succ_apply',drive]
    exact differential_deriv (fun s j => (Tree.push K)^[n] (P s) (child m i j))
      (fun j => drive K (P t) V n (child m i j)) (fun y => (K i y).mass a)
      (fun j b => ih (child m i j) b)

theorem slope_deriv {P : ℝ → Site → Law A} {V : Site → A → ℝ} {t : ℝ}
    (h : ∀ i a, HasDerivAt (fun s => (P s i).mass a) (V i a) t) (n : ℕ) (v : Word A N) :
    HasDerivAt (fun s => word ((Tree.push K)^[n] (P s)) v)
      (slope ((Tree.push K)^[n] (P t)) (drive K (P t) V n) v) t := by
  simpa only [word,slope,smul_eq_mul] using HasDerivAt.fun_finsetProd
    (u := Finset.univ) (f := fun (i : ↥(box N)) s =>
      ((Tree.push K)^[n] (P s) i.val).mass (v i))
    (f' := fun i => drive K (P t) V n i.val (v i))
    (fun i _ => drive_deriv K h n i.val (v i))

variable {X : Type*} [TopologicalSpace X] {x : X}
    {P : X → Site → Law A} {V : X → Site → A → ℝ}

theorem push_continuous (hp : ∀ i a, ContinuousAt (fun y => (P y i).mass a) x)
    (n : ℕ) (i : Site) (a : A) :
    ContinuousAt (fun y => ((Tree.push K)^[n] (P y) i).mass a) x := by
  induction n generalizing i a with
  | zero => exact hp i a
  | succ n ih =>
    simp only [Function.iterate_succ_apply',Tree.push,Law.bind_mass,Law.mean,Law.array]
    unfold ContinuousAt
    refine tendsto_finsetSum _ fun y _ => Tendsto.mul_const _ ?_
    exact tendsto_finsetProd _ fun j _ => ih (child m i j) (y j)

theorem drive_continuous (hp : ∀ i a, ContinuousAt (fun y => (P y i).mass a) x)
    (hv : ∀ i a, ContinuousAt (fun y => V y i a) x)
    (n : ℕ) (i : Site) (a : A) :
    ContinuousAt (fun y => drive K (P y) (V y) n i a) x := by
  induction n generalizing i a with
  | zero => exact hv i a
  | succ n ih =>
    simp only [drive,differential,Law.mean,Law.array]
    unfold ContinuousAt
    refine tendsto_finsetSum _ fun j _ => tendsto_finsetSum _ fun b _ =>
      Tendsto.mul (ih (child m i j) b) ?_
    refine tendsto_finsetSum _ fun y _ => Tendsto.mul_const _ ?_
    exact tendsto_finsetProd _ fun k _ => push_continuous K hp n (child m i k) (y k)

theorem slope_continuous (hp : ∀ i a, ContinuousAt (fun y => (P y i).mass a) x)
    (hv : ∀ i a, ContinuousAt (fun y => V y i a) x)
    (n : ℕ) (v : Word A N) :
    ContinuousAt (fun y => slope ((Tree.push K)^[n] (P y)) (drive K (P y) (V y) n) v) x := by
  unfold ContinuousAt slope
  refine tendsto_finsetSum _ fun i _ => Tendsto.mul ?_ (drive_continuous K hp hv n i.val (v i))
  exact tendsto_finsetProd _ fun j _ => push_continuous K hp n j.val (v j)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Flow
end
