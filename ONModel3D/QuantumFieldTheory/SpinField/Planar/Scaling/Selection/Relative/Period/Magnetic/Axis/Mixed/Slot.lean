module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Axis.Mixed.Kernel
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Response.Arc.Column
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Axis.Near

/-! The product rule and the two diagonal blocks of the slot transport. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Axis.Mixed

open Selection.Return.Local Selection.Return.Local.Response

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

local instance jetSlotGroup (N : ℕ) : NormedAddCommGroup (Jet ℂ N) := inducedGroup (Jet ℂ N)
local instance jetSlotSpace (N : ℕ) : NormedSpace ℝ (Jet ℂ N) := inducedSpace (Jet ℂ N)

open Letter.Packet.Field.Low (Outer Inner)
open Smooth (Available Label Region neutral kernel)

section
variable {n q : ℕ} (W : (Fin r ⊕ Fin 2) → Label s) (ψ : QuotientRing (Fin r) a.drift M →ₐ[ℝ] RealJet (n+1))

/-- Lower the order of every entry of a column. -/
def project (r n : ℕ) : ((Fin r ⊕ Fin 2) → Jet ℂ (n+1)) →L[ℝ] ((Fin r ⊕ Fin 2) → Jet ℂ n) :=
  ContinuousLinearMap.pi fun i => (LinearMap.toContinuousLinearMap
    ((Jet.project n).toLinearMap.restrictScalars ℝ)).comp (ContinuousLinearMap.proj i)

/-- Differentiate every entry of a column. -/
def dot (r n : ℕ) : ((Fin r ⊕ Fin 2) → Jet ℂ (n+1)) →L[ℝ] ((Fin r ⊕ Fin 2) → Jet ℂ n) :=
  ContinuousLinearMap.pi fun i => (LinearMap.toContinuousLinearMap
    ((Jet.dot n).restrictScalars ℝ)).comp (ContinuousLinearMap.proj i)

/-- A matrix of jets acting on columns. -/
def matrix (G : (Fin r ⊕ Fin 2) → (Fin r ⊕ Fin 2) → Jet ℂ n) : ((Fin r ⊕ Fin 2) → Jet ℂ n) →L[ℝ] ((Fin r ⊕ Fin 2) → Jet ℂ n) :=
  LinearMap.toContinuousLinearMap ((Matrix.of G).mulVecLin.restrictScalars ℝ)

theorem matrix_apply (G : (Fin r ⊕ Fin 2) → (Fin r ⊕ Fin 2) → Jet ℂ n) (c : (Fin r ⊕ Fin 2) → Jet ℂ n) (i : (Fin r ⊕ Fin 2)) :
    matrix G c i = ∑ j, G i j*c j := rfl

private def switch (l : Fin q) : (Fin q → (Fin r ⊕ Fin 2)) × (Fin r ⊕ Fin 2) ≃ (Fin q → (Fin r ⊕ Fin 2)) × (Fin r ⊕ Fin 2) where
  toFun x := (Function.update x.1 l x.2,x.1 l)
  invFun x := (Function.update x.1 l x.2,x.1 l)
  left_inv x := by simp only [Function.update_idem,Function.update_eq_self,Function.update_self]
  right_inv x := by simp only [Function.update_idem,Function.update_eq_self,Function.update_self]

theorem update {N : ℕ} (φ : QuotientRing (Fin r) a.drift M →ₐ[ℝ] RealJet N) (x : Region q)
    (c : Fin q → (Fin r ⊕ Fin 2) → Jet ℂ N) (l : Fin q) (y : (Fin r ⊕ Fin 2) → Jet ℂ N) :
    mixed a M W φ q x (Function.update c l y) = ∑ i : Fin q → (Fin r ⊕ Fin 2),
      y (i l)*(∏ k ∈ univ \ {l}, c k (i k))*(φ (Smooth.kernel a M (fun k => W (i k)) x)).val := by
  refine sum_congr rfl fun i _ => congrArg (·*_) ?_
  rw [← prod_update_of_mem (mem_univ l)]
  refine prod_congr rfl fun k _ => ?_
  by_cases h : k = l
  · subst k
    rw [Function.update_self,Function.update_self]
  · rw [Function.update_of_ne h,Function.update_of_ne h]

theorem move (φ : QuotientRing (Fin r) a.drift M →ₐ[ℝ] RealJet n) (x : Region q)
    (c : Fin q → (Fin r ⊕ Fin 2) → Jet ℂ n) (l : Fin q) (G : (Fin r ⊕ Fin 2) → (Fin r ⊕ Fin 2) → Jet ℂ n) :
    mixed a M W φ q x (Function.update c l (matrix G (c l))) = ∑ i : Fin q → (Fin r ⊕ Fin 2),
      (∏ k, c k (i k))*∑ j, G j (i l)*
        (φ (Smooth.kernel a M (Function.update (fun k => W (i k)) l (W j)) x)).val := by
  let H (i : Fin q → (Fin r ⊕ Fin 2)) := (φ (Smooth.kernel a M (fun k => W (i k)) x)).val
  let D (i : Fin q → (Fin r ⊕ Fin 2)) := ∏ k ∈ univ \ {l}, c k (i k)
  have h₁ : mixed a M W φ q x (Function.update c l (matrix G (c l))) =
      ∑ y : (Fin q → (Fin r ⊕ Fin 2)) × (Fin r ⊕ Fin 2), G (y.1 l) y.2*c l y.2*D y.1*H y.1 := by
    rw [update,Fintype.sum_prod_type]
    refine sum_congr rfl fun i _ => ?_
    rw [matrix_apply,sum_mul,sum_mul]
  have h₂ : ∑ i : Fin q → (Fin r ⊕ Fin 2), (∏ k, c k (i k))*∑ j, G j (i l)*
      (φ (Smooth.kernel a M (Function.update (fun k => W (i k)) l (W j)) x)).val =
        ∑ y : (Fin q → (Fin r ⊕ Fin 2)) × (Fin r ⊕ Fin 2), (c l (y.1 l)*D y.1)*(G y.2 (y.1 l)*H (Function.update y.1 l y.2)) := by
    rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun j _ => ?_
    have h₃ : ∏ k, c k (i k) = c l (i l)*D i := by
      rw [← mul_prod_erase univ (fun k => c k (i k)) (mem_univ l),← sdiff_singleton_eq_erase]
    have h₄ : Function.update (fun k => W (i k)) l (W j) =
        fun k => W (Function.update i l j k) := by
      funext k
      by_cases h : k = l
      · subst k
        simp only [Function.update_self]
      · simp only [Function.update_of_ne h]
    rw [h₃,h₄]
  rw [h₁,h₂]
  refine Fintype.sum_equiv (switch l) _ _ fun y => ?_
  have h₅ : D (Function.update y.1 l y.2) = D y.1 := prod_congr rfl fun k hk => by
    rw [Function.update_of_ne (notMem_singleton.mp (mem_sdiff.mp hk).2)]
  change _ = (c l (Function.update y.1 l y.2 l)*D (Function.update y.1 l y.2))*(G (y.1 l)
    (Function.update y.1 l y.2 l)*H (Function.update (Function.update y.1 l y.2) l (y.1 l)))
  rw [h₅,Function.update_self,Function.update_idem,Function.update_eq_self]
  ring

/-- The derivative of a correlation with columns of higher order. -/
theorem differentiate (x : Region q) (c : Fin q → (Fin r ⊕ Fin 2) → Jet ℂ (n+1)) :
    Jet.dot n (mixed a M W ψ q x c) =
      ∑ l, mixed a M W (lower a M ψ) q x (Function.update (project r n ∘ c) l
        (dot r n (c l))) +
      ∑ i : Fin q → (Fin r ⊕ Fin 2), (∏ l, project r n (c l) (i l))*
        RealJet.dot n (ψ (Smooth.kernel a M (fun l => W (i l)) x)) := by
  simp only [update]
  rw [mixed,map_sum,sum_comm,← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [Jet.dot_mul,dot_prod,sum_mul,map_prod]
  rfl

theorem truncate (x : Region q) (c : Fin q → (Fin r ⊕ Fin 2) → Jet ℂ (n+1)) :
    Jet.project n (mixed a M W ψ q x c) =
      mixed a M W (lower a M ψ) q x (project r n ∘ c) := by
  rw [mixed,map_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [map_mul,map_prod]
  rfl

end

open UniqueCFT.Rigidity.Profile (Vector Cutoff)
open NonGaussian (betaChi)
open Letter.Packet.Field.Low (Outer Inner)
open Smooth (Available Label Region neutral kernel Grid.point)
open Short.Spin (Seed label Prepared)

variable {a M} {n q : ℕ} {he : Outer v} {z : Level s he 3} (p : Projection z)
    {w : Letter.Period.Neutral s} {u : Fin r → Jet ℂ n}
    {ψ : QuotientRing (Fin r) a.drift M →ₐ[ℝ] RealJet (n+1)}

def block (γ : Fin r → Fin r → Jet ℂ n) (δ : Jet ℂ n) : (Fin r ⊕ Fin 2) → (Fin r ⊕ Fin 2) → Jet ℂ n
  | .inl i, .inl j => γ i j
  | .inr i, .inr j => if i = j then δ else 0
  | _, _ => 0

def row (W : (Fin r ⊕ Fin 2) → Label s) (ψ : QuotientRing (Fin r) a.drift M →ₐ[ℝ] RealJet (n+1))
    (i : Fin q → (Fin r ⊕ Fin 2)) (c : Region q) (G : ℕ → (Fin r ⊕ Fin 2) → (Fin r ⊕ Fin 2) → Jet ℂ n) (l : Fin q) (d : ℕ) : Jet ℂ n :=
  ∑ j, G d j (i l) * (lower a M ψ
    (Smooth.kernel a M (Function.update (fun k => W (i k)) l (W j)) c)).val

variable {V : Spectrum s 3} {f : Seed v} {α : ℝ} {t : MvPowerSeries (Fin r) ℝ}

set_option maxHeartbeats 800000 in
theorem resonance (hu : Moves a M w ψ u) (hp : Prepared a V f t α)
    {ν : Collision.State} {S₀ : LatticeFamily} {g : RealTest} (hν : IsFreeBoundaryState betaChi ν)
    (hS : IsRawField S₀) (hf : g ≠ 0) (hQ : Q ∈ clusterLaws ν S₀ g)
    {χ : Vector → ℝ} {ρ : ℝ} (hχ : Cutoff χ ρ)
    {γ : Fin r → Fin r → Jet ℂ n} {δ : Jet ℂ n} (hγ : Response.Slope p w ψ u χ γ)
    (hδ : Axis.Slope V f w ψ u χ δ) (i : Fin (q+1) → (Fin r ⊕ Fin 2))
    {y : Fin (q+1) → Site} (hy : Function.Injective y) (t₀ : ℕ) (l : Fin (q+1)) :
    let W := labels p w (label V f)
    let G := fun d => block (slotMatrix w ψ γ d) (motion ψ t δ d)
    Resonates (fun k => W (i k)) l y t₀ w ψ u χ
      (row W ψ i (Grid.point (width m) t₀ (meshOf y)) G l) := by
  intro W G T L
  let P := fun k => W (i k)
  let c := Grid.point (width m) t₀ (meshOf y)
  cases h : i l with
  | inl j =>
    have he : P l = Smooth.neutral p w j := congrArg W h
    have h₁ : (W (i l)).energy = 3 := by rw [h]; rfl
    have hr (d) : row W ψ i c G l d =
        ∑ k, slotMatrix w ψ γ d k j *
          (lower a M ψ (Smooth.kernel a M (Function.update P l (Smooth.neutral p w k)) c)).val := by
      rw [row,h,Fintype.sum_sum_type]
      simp only [G,block,zero_mul,sum_const_zero,add_zero]
      rfl
    simp only [h₁,show Grid.point (width m) t₀ (meshOf y) = c from rfl,hr]
    exact Response.near_slope p hu hp.available hν hS hf hQ hχ hγ P l j he y hy t₀ L
  | inr j =>
    have he : P l = label V f j := congrArg W h
    have h₁ : (W (i l)).energy = Δ := by rw [h]; rfl
    have hr (d) : row W ψ i c G l d =
        motion ψ t δ d * (lower a M ψ (Smooth.kernel a M P c)).val := by
      rw [row,h,Fintype.sum_sum_type]
      simp only [G,block,zero_mul,sum_const_zero,zero_add,ite_mul,sum_ite_eq',mem_univ,ite_true]
      change _ * (lower a M ψ (Smooth.kernel a M (Function.update P l (label V f j)) c)).val = _
      rw [← he,Function.update_eq_self]
    simp only [h₁,show Grid.point (width m) t₀ (meshOf y) = c from rfl,hr]
    exact Axis.near_limit hu hp hν hS hf hQ hχ hδ P l j he y hy t₀ L

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Axis.Mixed
end
