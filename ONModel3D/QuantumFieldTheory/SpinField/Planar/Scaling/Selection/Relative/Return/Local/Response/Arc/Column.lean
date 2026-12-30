module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Response.Arc.Relabel
public import UniqueCFT.Analysis.Rigidity.Ward.Approximation

/-! Algebra of the response of a correlation with jet columns: the derivative falls on
the columns and on the correlation, and a matrix at one label moves to its column. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Response

open Critical Reference Reference.Action Reference.Action.Series
open Letter.Packet.Field
open Letter.Packet.Field.Low (Setup)
open Letter.Period (StationaryCoordinates)
open Letter.Center (reading)
open Meet.Restart.Layer (shiftMap)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open UniqueCFT.Rigidity.Arc (QuotientRing Jet)
open Module MvPowerSeries Finset
open LocalTest (regular blend)
open Band.Path (amount amount_mono amount_nonneg pathRate pathRate_nonneg)
open Band (Frame Spectrum)
open Digit.Hole (ShiftedTail radius)
open Filter
open scoped Classical Topology

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {Q : FieldLaw 2} {Δ : ℝ} {m r : ℕ} {v : Model Q Δ m A}
    {s : Setup v r}
    (a : StationaryCoordinates v.K s.orthonormalBasis.toBasis
      (Letter.Center.Test.words v.estimates s.dynamics.Q) v.q s.dynamics.F)
    (M : ℕ)

local notation "R" => MvPowerSeries (Fin r) ℝ
local notation "Test" => Series (Fin r) (regular v.fixed)
local notation "B" => QuotientRing (Fin r) a.drift M
local notation "S" => shiftMap v.fixed v.homogeneous
local notation "b" => (width m:ℝ)

open UniqueCFT.Rigidity.Arc (RealJet inducedGroup inducedSpace)

local instance (N : ℕ) : NormedAddCommGroup (Jet ℂ N) := inducedGroup (Jet ℂ N)
local instance (N : ℕ) : NormedSpace ℝ (Jet ℂ N) := inducedSpace (Jet ℂ N)

open Letter.Packet.Field.Low (Outer Inner)
open Smooth (Available Label Region neutral kernel)

variable {n q : ℕ} {he : Outer v} {z : Level s he 3} (p : Projection z)
    (w : Letter.Period.Neutral s) (ψ : QuotientRing (Fin r) a.drift M →ₐ[ℝ] RealJet (n+1))

/-- Lower the order of every entry of a column. -/
def columnProject (r n : ℕ) : (Fin r → Jet ℂ (n+1)) →L[ℝ] (Fin r → Jet ℂ n) :=
  ContinuousLinearMap.pi fun i => (LinearMap.toContinuousLinearMap
    ((Jet.project n).toLinearMap.restrictScalars ℝ)).comp (ContinuousLinearMap.proj i)

/-- Differentiate every entry of a column. -/
def columnDot (r n : ℕ) : (Fin r → Jet ℂ (n+1)) →L[ℝ] (Fin r → Jet ℂ n) :=
  ContinuousLinearMap.pi fun i => (LinearMap.toContinuousLinearMap
    ((Jet.dot n).restrictScalars ℝ)).comp (ContinuousLinearMap.proj i)

/-- A matrix of jets acting on columns. -/
def columnMatrix (G : Fin r → Fin r → Jet ℂ n) : (Fin r → Jet ℂ n) →L[ℝ] (Fin r → Jet ℂ n) :=
  LinearMap.toContinuousLinearMap ((Matrix.of G).mulVecLin.restrictScalars ℝ)

theorem columnMatrix_apply (G : Fin r → Fin r → Jet ℂ n) (c : Fin r → Jet ℂ n) (i : Fin r) :
    columnMatrix G c i = ∑ j, G i j*c j := rfl

private def exchange (l : Fin q) : (Fin q → Fin r) × Fin r ≃ (Fin q → Fin r) × Fin r where
  toFun x := (Function.update x.1 l x.2,x.1 l)
  invFun x := (Function.update x.1 l x.2,x.1 l)
  left_inv x := by simp only [Function.update_idem,Function.update_eq_self,Function.update_self]
  right_inv x := by simp only [Function.update_idem,Function.update_eq_self,Function.update_self]

theorem arc_update {N : ℕ} (φ : QuotientRing (Fin r) a.drift M →ₐ[ℝ] RealJet N) (x : Region q)
    (c : Fin q → Fin r → Jet ℂ N) (l : Fin q) (y : Fin r → Jet ℂ N) :
    arcKernel a M p w φ q x (Function.update c l y) = ∑ i : Fin q → Fin r,
      y (i l)*(∏ k ∈ univ \ {l}, c k (i k))*(φ (kernel a M (fun k => neutral p w (i k)) x)).val := by
  refine sum_congr rfl fun i _ => congrArg (·*_) ?_
  rw [← prod_update_of_mem (mem_univ l)]
  refine prod_congr rfl fun k _ => ?_
  by_cases h : k = l
  · subst k
    rw [Function.update_self,Function.update_self]
  · rw [Function.update_of_ne h,Function.update_of_ne h]

theorem arc_matrix (φ : QuotientRing (Fin r) a.drift M →ₐ[ℝ] RealJet n) (x : Region q)
    (c : Fin q → Fin r → Jet ℂ n) (l : Fin q) (G : Fin r → Fin r → Jet ℂ n) :
    arcKernel a M p w φ q x (Function.update c l (columnMatrix G (c l))) = ∑ i : Fin q → Fin r,
      (∏ k, c k (i k))*∑ j, G j (i l)*
        (φ (kernel a M (Function.update (fun k => neutral p w (i k)) l (neutral p w j)) x)).val := by
  let H (i : Fin q → Fin r) := (φ (kernel a M (fun k => neutral p w (i k)) x)).val
  let D (i : Fin q → Fin r) := ∏ k ∈ univ \ {l}, c k (i k)
  have h₁ : arcKernel a M p w φ q x (Function.update c l (columnMatrix G (c l))) =
      ∑ y : (Fin q → Fin r) × Fin r, G (y.1 l) y.2*c l y.2*D y.1*H y.1 := by
    rw [arc_update,Fintype.sum_prod_type]
    refine sum_congr rfl fun i _ => ?_
    rw [columnMatrix_apply,sum_mul,sum_mul]
  have h₂ : ∑ i : Fin q → Fin r, (∏ k, c k (i k))*∑ j, G j (i l)*
      (φ (kernel a M (Function.update (fun k => neutral p w (i k)) l (neutral p w j)) x)).val =
        ∑ y : (Fin q → Fin r) × Fin r, (c l (y.1 l)*D y.1)*(G y.2 (y.1 l)*H (Function.update y.1 l y.2)) := by
    rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun j _ => ?_
    have h₃ : ∏ k, c k (i k) = c l (i l)*D i := by
      rw [← mul_prod_erase univ (fun k => c k (i k)) (mem_univ l),← sdiff_singleton_eq_erase]
    have h₄ : Function.update (fun k => neutral p w (i k)) l (neutral p w j) =
        fun k => neutral p w (Function.update i l j k) := by
      funext k
      by_cases h : k = l
      · subst k
        rw [Function.update_self,Function.update_self]
      · rw [Function.update_of_ne h,Function.update_of_ne h]
    rw [h₃,h₄]
  rw [h₁,h₂]
  refine Fintype.sum_equiv (exchange l) _ _ fun y => ?_
  have h₅ : D (Function.update y.1 l y.2) = D y.1 := prod_congr rfl fun k hk => by
    rw [Function.update_of_ne (notMem_singleton.mp (mem_sdiff.mp hk).2)]
  change _ = (c l (Function.update y.1 l y.2 l)*D (Function.update y.1 l y.2))*(G (y.1 l)
    (Function.update y.1 l y.2 l)*H (Function.update (Function.update y.1 l y.2) l (y.1 l)))
  rw [h₅,Function.update_self,Function.update_idem,Function.update_eq_self]
  ring

private theorem dot_prod (J : Finset (Fin q)) (f : Fin q → Jet ℂ (n+1)) :
    Jet.dot n (∏ l ∈ J, f l) = ∑ l ∈ J, Jet.dot n (f l)*∏ k ∈ J \ {l}, Jet.project n (f k) := by
  induction J using Finset.induction_on with
  | empty =>
    rw [prod_empty,sum_empty]
    have h := Jet.dot_mul (F := ℂ) (n := n) 1 1
    have h₁ : Jet.project n (1 : Jet ℂ (n+1)) = 1 := map_one _
    rw [one_mul,h₁,mul_one,one_mul] at h
    exact left_eq_add.mp h
  | insert i J hi ih =>
    rw [prod_insert hi,Jet.dot_mul,ih,sum_insert hi,map_prod,mul_sum]
    refine congrArg₂ (·+·) ?_ (sum_congr rfl fun l hl => ?_)
    · rw [sdiff_singleton_eq_erase,erase_insert hi]
    · have hli : i ∉ ({l} : Finset (Fin q)) := fun h => hi (mem_singleton.mp h ▸ hl)
      rw [insert_sdiff_of_notMem _ hli,prod_insert fun h => hi (mem_sdiff.mp h).1]
      ring

/-- The derivative of a correlation with columns of higher order. -/
theorem arc_dot (x : Region q) (c : Fin q → Fin r → Jet ℂ (n+1)) :
    Jet.dot n (arcKernel a M p w ψ q x c) =
      ∑ l, arcKernel a M p w (lower a M ψ) q x (Function.update (columnProject r n ∘ c) l
        (columnDot r n (c l))) +
      ∑ i : Fin q → Fin r, (∏ l, columnProject r n (c l) (i l))*
        RealJet.dot n (ψ (kernel a M (fun l => neutral p w (i l)) x)) := by
  simp only [arc_update]
  rw [arcKernel,map_sum,sum_comm,← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [Jet.dot_mul,dot_prod,sum_mul,map_prod]
  rfl

theorem arc_project (x : Region q) (c : Fin q → Fin r → Jet ℂ (n+1)) :
    Jet.project n (arcKernel a M p w ψ q x c) =
      arcKernel a M p w (lower a M ψ) q x (columnProject r n ∘ c) := by
  rw [arcKernel,map_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [map_mul,map_prod]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Response
end
