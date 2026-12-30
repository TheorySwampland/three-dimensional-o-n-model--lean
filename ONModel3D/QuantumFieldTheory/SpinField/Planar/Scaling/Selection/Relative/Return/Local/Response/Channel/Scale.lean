module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Response.Channel.Slot
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Response.Leg.Transfer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Response.Slot.Limit
public import UniqueCFT.Analysis.Rigidity.Ward.Channel
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Response.Slot.Limit
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Smooth.Dilation
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Response.Leg.Transfer
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Response.Slot.Order

/-! The rows of an insertion near a label scale by one block: every output level has one
growth rate up to a nilpotent matrix of jets. -/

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

open UniqueCFT.Rigidity.Arc (RealJet)

attribute [local instance] jetGroup jetSpace

open UniqueCFT.Rigidity.Profile (Vector)
open UniqueCFT.Rigidity.Ward (pairAt Channels)
open Letter.Packet.Field.Low (Outer Inner)
open Smooth (Available Label separated neutral insertionScale insertionCorrection outputKernel Grid.snap pairSite)
open Pair (multiplySeries)

local notation "β" => ((width m:ℝ)^(3:ℝ))

section Algebra

variable {n : ℕ} {I K : Type*} [Fintype I] [Fintype K] [DecidableEq I] [DecidableEq K]

theorem two_sided {A : Matrix I I (Jet ℂ n)} {D : Matrix K K (Jet ℂ n)} {α δ : ℝ}
    (hA : ∀ i j, Jet.constant ℂ n (A i j) = 0) (hD : ∀ i j, Jet.constant ℂ n (D i j) = 0)
    {F : Module.End ℝ (Matrix I K (Jet ℂ n))} (hF : ∀ X, F X = (α*δ) • ((1+A)*X*(1+D))) :
    ∃ k, (F-(α*δ) • 1)^k = 0 := by
  let l : Module.End ℝ (Matrix I K (Jet ℂ n)) :=
    { toFun := fun X => A*X, map_add' := Matrix.mul_add A, map_smul' := fun c X => Matrix.mul_smul A c X }
  let r : Module.End ℝ (Matrix I K (Jet ℂ n)) :=
    { toFun := fun X => X*D, map_add' := fun X Y => Matrix.add_mul X Y D
      map_smul' := fun c X => Matrix.smul_mul c X D }
  have hl (k : ℕ) (X) : (l^k) X = A^k*X := by
    induction k generalizing X with
    | zero => rw [pow_zero,pow_zero,Matrix.one_mul]; rfl
    | succ k ih => rw [pow_succ l k,mul_apply_eq_comp,ih,pow_succ A k,Matrix.mul_assoc]; rfl
  have hr (k : ℕ) (X) : (r^k) X = X*D^k := by
    induction k generalizing X with
    | zero => rw [pow_zero,pow_zero,Matrix.mul_one]; rfl
    | succ k ih => rw [pow_succ r k,mul_apply_eq_comp,ih,pow_succ' D k,← Matrix.mul_assoc]; rfl
  have hl₀ : IsNilpotent l := ⟨n+1,LinearMap.ext fun X => by
    rw [hl,matrix_nilpotent hA,Matrix.zero_mul]; rfl⟩
  have hr₀ : IsNilpotent r := ⟨n+1,LinearMap.ext fun X => by
    rw [hr,matrix_nilpotent hD,Matrix.mul_zero]; rfl⟩
  have hc : Commute l r := LinearMap.ext fun X => (Matrix.mul_assoc A X D).symm
  let N := l+r+l*r
  have hN : IsNilpotent N := by
    have h₁ : IsNilpotent (l+r) := hc.isNilpotent_add hl₀ hr₀
    have h₂ : IsNilpotent (l*r) := hc.isNilpotent_mul_left hr₀
    have h₃ : Commute (l+r) (l*r) :=
      ((Commute.refl l).mul_right hc).add_left (hc.symm.mul_right (Commute.refl r))
    exact h₃.isNilpotent_add h₁ h₂
  obtain ⟨k,hk⟩ := hN
  have hs : F-(α*δ) • 1 = (α*δ) • N := by
    refine LinearMap.ext fun X => ?_
    rw [LinearMap.sub_apply,hF]
    change (α*δ) • ((1+A)*X*(1+D))-(α*δ) • X = (α*δ) • (A*X+X*D+A*(X*D))
    rw [← smul_sub]
    congr 1
    simp only [Matrix.add_mul,Matrix.mul_add,Matrix.one_mul,Matrix.mul_one,Matrix.mul_assoc]
    abel
  exact ⟨k,by rw [hs,smul_pow,hk,smul_zero]⟩

end Algebra

variable {a M} {T e : ℝ} {n : ℕ} {he : Outer v} {z : Level s he 3} (p : Projection z)
    (w : Letter.Period.Neutral s)

private theorem row_pair (H : Test →ₗ[R] R) {I : Type*} [Fintype I] {x y : Test} {f g : I → R}
    {X Y : I → Test} (hx : Product.Agrees a M x (∑ i, f i • X i)) (hy : Product.Agrees a M y (∑ i, g i • Y i))
    (u : Site) : a.eval M (H (blend x (linear (S u) y))) =
      ∑ i, ∑ j, a.eval M (f i)*(a.eval M (g j)*a.eval M (H (blend (X i) (linear (S u) (Y j))))) := by
  have h₁ := hx.scalar (H.comp (multiplySeries (linear (S u) y)))
  have h₂ (i : I) := hy.scalar (H.comp ((multiplySeries (X i)).comp (linear (S u))))
  have h₃ (x : Test) : H (blend x (linear (S u) y)) = H (multiplySeries (linear (S u) y) x) :=
    congrArg H (LocalTest.blend_comm _ _)
  rw [h₃]
  refine h₁.trans ?_
  rw [map_sum,map_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [map_smul,smul_eq_mul,map_mul,← mul_sum]
  congr 1
  change a.eval M (H (multiplySeries (linear (S u) y) (X i))) = _
  rw [← h₃]
  refine (h₂ i).trans ?_
  rw [map_sum,map_sum]
  exact sum_congr rfl fun j _ => by rw [map_smul,smul_eq_mul,map_mul]; rfl

theorem snap_pair (n : ℕ) (x : Vector) : Grid.snap (width m) n (pairAt x) = pairSite (Grid.snap (width m) n x) := by
  funext i
  obtain ⟨i,k⟩ := i
  by_cases h : i = 0
  · simp only [Grid.snap,pairSite,pairAt,h,ite_true,mul_zero,Int.floor_zero]
  · simp only [Grid.snap,pairSite,pairAt,h,ite_false]

theorem output_scale (h : Available s) (V : Spectrum s T) (i : Band.EnergyIndex v T e) (l k : Fin r)
    {x : Vector} (hx : x ≠ 0) :
    outputKernel a M V i ![neutral p w l,neutral p w k] (pairAt (b⁻¹ • x)) =
      ∑ j, rowTransfer (a := a) (M := M) V e 1 i j*∑ q, ∑ q', a.eval M (insertionScale w 1 q l)*
        (a.eval M (insertionScale w 1 q' k)*
          outputKernel a M V j ![neutral p w q,neutral p w q'] (pairAt x)) := by
  have hb₀ : b ≠ 0 := (zero_lt_one.trans (Smooth.base_one v)).ne'
  obtain ⟨V₃⟩ := h.2 3 le_rfl
  have hi : Inner v := V₃.inside.low V₃.cutoff
  apply sub_eq_zero.mp
  rw [← Module.forall_dual_apply_eq_zero_iff ℝ]
  intro L
  rw [map_sub,sub_eq_zero]
  have hl := (Smooth.output_tendsto a M V h i ![neutral p w l,neutral p w k] L
    (pair_region (smul_ne_zero (inv_ne_zero hb₀) hx))).comp (tendsto_add_atTop_nat 1)
  refine tendsto_nhds_unique hl ?_
  have hr := tendsto_finsetSum (univ : Finset (Band.EnergyIndex v T e)) fun j _ =>
    tendsto_finsetSum (univ : Finset (Fin r)) fun q _ => tendsto_finsetSum (univ : Finset (Fin r)) fun q' _ =>
      Smooth.output_tendsto a M V h j ![neutral p w q,neutral p w q']
        (L.comp (LinearMap.mulLeft ℝ (rowTransfer (a := a) (M := M) V e 1 i j*
          (a.eval M (insertionScale w 1 q l)*a.eval M (insertionScale w 1 q' k))))) (pair_region hx)
  have hlim : L (∑ j, rowTransfer (a := a) (M := M) V e 1 i j*∑ q, ∑ q', a.eval M (insertionScale w 1 q l)*
      (a.eval M (insertionScale w 1 q' k)*
        outputKernel a M V j ![neutral p w q,neutral p w q'] (pairAt x))) =
      ∑ j, ∑ q, ∑ q', (L.comp (LinearMap.mulLeft ℝ (rowTransfer (a := a) (M := M) V e 1 i j*
          (a.eval M (insertionScale w 1 q l)*a.eval M (insertionScale w 1 q' k)))))
            (outputKernel a M V j ![neutral p w q,neutral p w q'] (pairAt x)) := by
    simp only [map_sum,mul_sum]
    refine sum_congr rfl fun j _ => sum_congr rfl fun q _ => sum_congr rfl fun q' _ => congrArg L ?_
    change _ = rowTransfer V e 1 i j*(_*_)*_
    ring
  rw [hlim]
  refine hr.congr fun N => ?_
  have hsnap : Grid.snap (width m) (N+1) (pairAt (b⁻¹ • x)) = pairSite (Grid.snap (width m) N x) := by
    rw [snap_pair]
    congr 1
    funext k
    change ⌊b^(N+1)*(b⁻¹*x k)⌋ = ⌊b^N*x k⌋
    rw [pow_succ]
    congr 1
    field_simp
  let y := Grid.snap (width m) N x
  have hout (N' : ℕ) (j : Band.EnergyIndex v T e) (q q' : Fin r) :
      Smooth.output a M V j ![neutral p w q,neutral p w q'] N' (pairSite y) =
        a.eval M (rowAt V j N' (blend ((neutral p w q).input N') (linear (S y) ((neutral p w q').input N')))) :=
    (leg_group a M V j N' (Smooth.batch ![neutral p w q,neutral p w q'] N') y).symm
  change _ = L (Smooth.output a M V i ![neutral p w l,neutral p w k] (N+1) _)
  rw [hsnap,hout,rowAt_shift V i N 1,map_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [row_pair (rowAt V j N) (neutral_shift p hi N 1 l) (neutral_shift p hi N 1 k),mul_sum,map_sum]
  refine sum_congr rfl fun q _ => ?_
  rw [mul_sum,map_sum]
  refine sum_congr rfl fun q' _ => congrArg L ?_
  rw [snap_pair,hout]
  change rowTransfer V e 1 i j*(_*_)*_ = rowTransfer V e 1 i j*(_*(_*_))
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Response
end
