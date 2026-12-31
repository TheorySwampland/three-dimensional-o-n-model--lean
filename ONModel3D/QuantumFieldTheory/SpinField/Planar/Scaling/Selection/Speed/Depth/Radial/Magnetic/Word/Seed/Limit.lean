module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Seed.Label
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Seed.Decay
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Smooth.Variation.Slot

/-! Replace the raw magnetic marks one at a time at the same grid
points. The power used on the original word is fixed by the measured
column, including all nilpotent orders. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Seed

open Critical hiding halfTurn
open Reference Reference.Action Reference.Action.Series
open Letter.Packet.Field
open Letter.Packet.Field.Low (Setup)
open Letter.Period (StationaryCoordinates)
open Letter.Center (reading)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open UniqueCFT.Rigidity.Arc (QuotientRing)
open Module MvPowerSeries Finset Filter
open Selection.Return.Local
open LocalTest (regular blend)
open Band (Spectrum)
open Smooth (Available Label Region Mesh sites separated positions kernel batch)
open Product (indices groupedSeries joint)
open Letter.Period.Magnetic.Short (Scaled Advances Cloud snap region)
open Letter.Period.Magnetic.Short.Spin (Prepared label advances other_zero coord rotate_coord column_label)
open Letter.Packet.Field.Annulus.Symmetry (halfTurn)
open _root_.UniqueCFT.Rigidity.Arc.QuotientRing (residue residue_nil)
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
local notation "b" => (width m:ℝ)

variable {q : ℕ} {α : ℝ} {V : Spectrum s 3}
    {p : Letter.Period.Magnetic.Short.Spin.Seed v} {t : MvPowerSeries (Fin r) ℝ}

open Band.Path (amount amount_nonneg pathRate)
open Response (Settles)

variable {a} {x : Cloud q}

theorem drop (h : Prepared a V p t α) (hx : Function.Injective x)
    {γ : Fin q → ℝ} (hγ : ∀ i, γ i ≤ 3) (hg : Δ*q < ∑ i, γ i)
    (f : Fin q → Test) (hf : ∀ i, V.Above a M (γ i) (f i)) :
    Settles (fun n => ((a.eval M (t⁻¹))^q)^n * joint a M f (sites (snap m n x))) 0 := by
  let _ := Letter.Scalar.finite_ring a.drift M
  have hb := Smooth.base_one v
  have hp := zero_lt_one.trans hb
  obtain ⟨d,K,hx'⟩ := Letter.Period.Magnetic.Short.depth hb hx
  let ρ := residue a.drift M a.experiment.zero
  have he : ρ ((a.eval M (t⁻¹))^q) = b^(Δ*q) := by
    rw [map_pow,Pair.residue_eval,constantCoeff_inv,h.base,Real.rpow_neg hp.le,
      inv_inv,Real.rpow_mul hp.le,Real.rpow_natCast]
  refine power_zero ρ (residue_nil _ _ _) (z := (a.eval M (t⁻¹))^q)
    (d := d) (γ := ∑ i, γ i) (by rw [he]; exact Real.rpow_pos_of_pos hp _)
    hp (by rw [he]; exact Real.rpow_lt_rpow_of_exponent_lt hb hg) ?_
  intro L
  obtain ⟨N,k,j,_,H,hH,h₁⟩ := Product.separated a M V h.available.1 hγ L K
  let P := ∏ i, Band.Path.amount v M k j (f i)
  have hP : 0 ≤ P := prod_nonneg fun _ _ => Band.Path.amount_nonneg ..
  refine ⟨N,H*P,mul_nonneg hH hP,?_⟩
  filter_upwards [hx'] with n hn
  exact (h₁ _ _ f hn.1 hn.2 hf).trans_eq (mul_right_comm ..)

theorem one_high (h : Prepared a V p t α) (hα : Δ < α)
    (hx : Function.Injective x) (i : Fin q) (f : Fin q → Test)
    (hi : V.Above a M α (f i)) (hf : ∀ j, j ≠ i → V.Above a M Δ (f j)) :
    Settles (fun n => ((a.eval M (t⁻¹))^q)^n * joint a M f (sites (snap m n x))) 0 := by
  let γ (j : Fin q) := if j = i then α else Δ
  have hγ (j) : γ j ≤ 3 := by
    unfold γ
    split
    · exact h.upper
    exact h.lower.trans h.upper
  have hg : Δ*q < ∑ j, γ j := by
    have hh : (∑ _ : Fin q, Δ) < ∑ j, γ j := by
      refine sum_lt_sum (fun j _ => ?_) ⟨i,mem_univ _,?_⟩
      · unfold γ
        split
        · exact h.lower
        exact le_rfl
      simpa only [γ,ite_true] using hα
    simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_comm] using hh
  refine drop M h hx hγ hg f fun j => ?_
  by_cases hj : j = i
  · subst j
    rw [show γ i = α from ite_eq_left rfl]
    exact hi
  rw [show γ j = Δ from ite_eq_right hj]
  exact hf j hj

theorem joint_sub (a : StationaryCoordinates v.K s.orthonormalBasis.toBasis
      (Letter.Center.Test.words v.estimates s.dynamics.Q) v.q s.dynamics.F)
    (f : Fin q → Test) (y : Fin q → Site) (i : Fin q) (g z : Test) :
    joint a M (Function.update f i g) y - joint a M (Function.update f i z) y =
      joint a M (Function.update f i (g-z)) y := by
  rw [joint,joint,joint,Product.observation,Product.observation,Product.observation,← map_sub,
    ← map_sub,Smooth.grouped_update_sub _ Product.indices_nodup _ _ _ (by simp [indices])]

def select (V : Spectrum s 3) (p : Letter.Period.Magnetic.Short.Spin.Seed v)
    (c : Fin q → Fin 2) (D : Finset (Fin q)) (i : Fin q) : Test :=
  if i ∈ D then embed (p.test (c i)) else (label V p (c i)).input 0

theorem selected (h : Prepared a V p t α) (hα : Δ < α)
    (hx : Function.Injective x) (c : Fin q → Fin 2) (D : Finset (Fin q)) :
    Settles (fun n => ((a.eval M (t⁻¹))^q)^n *
      joint a M (select V p c D) (sites (snap m n x)))
      (kernel a M (label V p ∘ c) (region x)) := by
  induction D using Finset.induction_on with
  | empty =>
    have he : select V p c ∅ = batch (label V p ∘ c) 0 := by
      funext i
      simp only [select,notMem_empty,ite_false,batch,Function.comp_apply]
    intro L
    refine (Smooth.kernel_tendsto a M h.available (label V p ∘ c) L
      (show region x ∈ separated q from hx)).congr fun n => ?_
    rw [he]
    exact congrArg L (restore M h c n (sites (snap m n x)))
  | @insert i D hi ih =>
    let f := select V p c D
    let g : Test := embed (p.test (c i))
    let z := (label V p (c i)).input 0
    have h₁ : select V p c (insert i D) = Function.update f i g := by
      funext j
      by_cases hj : j = i
      · subst j
        rw [Function.update_self,select,ite_eq_left (mem_insert_self _ _)]
      rw [Function.update_of_ne hj]
      simp only [select,f,mem_insert,hj,false_or]
    have h₂ : Function.update f i z = f := by
      have he : f i = z := ite_eq_right hi
      rw [← he,Function.update_eq_self]
    have hh := one_high M h hα hx i (Function.update f i (g-z))
      (by rw [Function.update_self]; exact remainder M h (c i))
      (fun j hj => by
        rw [Function.update_of_ne hj]
        unfold f select
        split
        · exact above M h (c j)
        exact Smooth.batch_above a M V (label V p ∘ c) 0 j)
    intro L
    have ht := (hh L).add (ih L)
    rw [map_zero,zero_add] at ht
    refine ht.congr fun n => ?_
    rw [← map_add,← mul_add,← joint_sub M a f _ i g z,h₂,h₁,sub_add_cancel]

theorem magnetic (h : Prepared a V p t α) (hα : Δ < α)
    (hx : Function.Injective x) (c : Fin q → Fin 2) :
    Settles (fun n => ((a.eval M (t⁻¹))^q)^n *
      joint a M (fun i => embed (p.test (c i))) (sites (snap m n x)))
      (kernel a M (label V p ∘ c) (region x)) := by
  have he : select V p c univ = fun i => embed (p.test (c i)) := by
    funext i
    exact ite_eq_left (mem_univ i)
  rw [← he]
  exact selected M h hα hx c univ

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Seed
end
