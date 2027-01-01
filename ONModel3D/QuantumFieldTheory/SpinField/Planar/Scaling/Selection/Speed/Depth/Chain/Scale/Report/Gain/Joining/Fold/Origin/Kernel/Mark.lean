module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Origin.Kernel.Snap
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Response.Real.Letter

/-! Replace the batch by the physical marks and read the coefficient by integration against the stationary law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Origin.Kernel

open Critical Reference Reference.Action Reference.Action.Series
open Letter.Packet.Field
open Letter.Packet.Field.Low (Setup Outer)
open Letter.Period (StationaryCoordinates Neutral)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open UniqueCFT.Rigidity.Arc (QuotientRing)
open Module MvPowerSeries Finset Filter
open Selection.Return.Local
open LocalTest (regular)
open Band (Spectrum)
open Smooth (Label sites separated kernel batch)
open Product (indices groupedSeries joint)
open Letter.Period.Magnetic.Short (Scaled Cloud snap region origin snap_origin)
open Letter.Period.Magnetic.Short.Spin (Prepared label advances)
open _root_.UniqueCFT.Rigidity.Arc.QuotientRing (residue)
open scoped Classical Topology

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {Q : FieldLaw 2} {Δ : ℝ} {m r : ℕ} {v : Model Q Δ m A}
    {s : Setup v r}
    {a : StationaryCoordinates v.K s.orthonormalBasis.toBasis
      (Letter.Center.Test.words v.estimates s.dynamics.Q) v.q s.dynamics.F}
    (M : ℕ) (w : Neutral s) {q : ℕ} {α : ℝ} {V : Spectrum s 3}
    {p : Letter.Period.Magnetic.Short.Spin.Seed v} {t : MvPowerSeries (Fin r) ℝ}
    {x : Cloud q}

local notation "R" => MvPowerSeries (Fin r) ℝ
local notation "Test" => Series (Fin r) (regular v.fixed)
local notation "B" => QuotientRing (Fin r) a.drift M
local notation "b" => (width m:ℝ)
local notation "ρ" => residue a.drift M a.experiment.zero
local notation "u" => (b^(3:ℝ) * (b^Δ)^q)

set_option maxHeartbeats 1200000

variable {he : Outer v} {z : Level s he 3} (π : Projection z)

private theorem sub (j : Fin r) (i : Fin q) (f : Fin q → Test) (g z : Test)
    (y : Fin (q+1) → Site) :
    joint a M (Fin.cons (w.centered j) (Function.update f i g)) y -
      joint a M (Fin.cons (w.centered j) (Function.update f i z)) y =
    joint a M (Fin.cons (w.centered j) (Function.update f i (g-z))) y := by
  have he (x : Test) : Function.update (Fin.cons (w.centered j) f : Fin (q+1) → Test) i.succ x =
      Fin.cons (w.centered j) (Function.update f i x) := by
    funext k
    cases k using Fin.cases with
    | zero => simp [Function.update_of_ne i.succ_ne_zero.symm]
    | succ k =>
      by_cases hk : k = i
      · subst k; simp
      simp [Function.update_of_ne hk,Function.update_of_ne ((Fin.succ_injective _).ne hk)]
  simpa only [he] using Seed.joint_sub M a
    (Fin.cons (w.centered j) f : Fin (q+1) → Test) y i.succ g z

theorem selected (h : Prepared a V p t α) (hα : Δ < α) (hx : Function.Injective (origin x))
    (j : Fin r) (c : Fin q → Fin 2) (D : Finset (Fin q)) :
    Tendsto (fun n => u^n * ρ (joint a M (Fin.cons (w.centered j) (Seed.select V p c D) :
      Fin (q+1) → Test) (sites (snap m n (origin x))))) atTop
      (𝓝 (ρ (kernel a M (Fin.cons (Smooth.neutral π w j) (label V p ∘ c)) (region (origin x))))) := by
  induction D using Finset.induction_on with
  | empty =>
    have he : Seed.select V p c ∅ = batch (label V p ∘ c) 0 := by
      funext i
      simp only [Seed.select,notMem_empty,ite_false,batch,Function.comp_apply]
    rw [he]
    exact snapped M w π h hx j c
  | @insert i D hi ih =>
    let f := Seed.select V p c D
    let g : Test := embed (p.test (c i))
    let z := (label V p (c i)).input 0
    have h₁ : Seed.select V p c (insert i D) = Function.update f i g := by
      funext k
      by_cases hk : k = i
      · subst k
        rw [Function.update_self,Seed.select,ite_eq_left (mem_insert_self _ _)]
      rw [Function.update_of_ne hk]
      simp only [Seed.select,f,mem_insert,hk,false_or]
    have h₂ : Function.update f i z = f := by
      have he : f i = z := ite_eq_right hi
      rw [← he,Function.update_eq_self]
    have hh := high M w h hα hx j i (Function.update f i (g-z))
      (by rw [Function.update_self]; exact Seed.remainder M h (c i))
      (fun k hk => by
        rw [Function.update_of_ne hk]
        unfold f Seed.select
        split
        · exact Seed.above M h (c k)
        exact Smooth.batch_above a M V (label V p ∘ c) 0 k)
    have ht := hh.add ih
    rw [zero_add] at ht
    refine ht.congr fun n => ?_
    rw [← mul_add,← map_add,← sub M w j i f g z,h₂,h₁,sub_add_cancel]

theorem mark (h : Prepared a V p t α) (hα : Δ < α) (hx : Function.Injective (origin x))
    (j : Fin r) (c : Fin q → Fin 2) :
    Tendsto (fun n => u^n * Response.letterIntegral v
      (Fin.cons (v.U.I v.fixed (s.dynamics.basis j)) (fun i => p.test (c i)) :
        Fin (q+1) → regular v.fixed) (sites (snap m n (origin x)))) atTop
      (𝓝 (ρ (kernel a M (Fin.cons (Smooth.neutral π w j) (label V p ∘ c)) (region (origin x))))) := by
  refine (selected M w π h hα hx j c univ).congr fun n => ?_
  rw [Response.joint_residue]
  congr 2
  funext i
  refine Fin.cases (w.centered_zero j) (fun k => ?_) i
  change term 0 (Seed.select V p c univ k) = p.test (c k)
  rw [Seed.select,ite_eq_left (mem_univ _),initial]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Origin.Kernel
end
