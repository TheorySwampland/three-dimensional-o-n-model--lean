module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Response.Slot.Map
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Product.Price.Joint

/-! The derivative of a product of tests in the couplings acts on one factor at a time. -/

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

open Letter.Period (seriesPartial seriesPartial_embed)
open Meet.Restart.Layer (unitTest)
open Product (joint groupedSeries indices)
open Smooth (Label)

section Algebra

variable {ι V : Type*} [AddCommGroup V] [Module ℝ V] [DecidableEq ι]

private theorem antidiagonal_shift (F : (ι →₀ ℕ) → (ι →₀ ℕ) → V) (d : ι →₀ ℕ) (j : ι) :
    ∑ p ∈ (HasAntidiagonal.antidiagonal (d+Finsupp.single j 1) : Finset ((ι →₀ ℕ) × (ι →₀ ℕ))),
      (p.1 j:ℝ) • F p.1 p.2 =
      ∑ p ∈ (HasAntidiagonal.antidiagonal d : Finset ((ι →₀ ℕ) × (ι →₀ ℕ))), ((p.1 j:ℝ)+1) • F (p.1+Finsupp.single j 1) p.2 := by
  symm
  refine sum_of_injOn (fun p => (p.1+Finsupp.single j 1,p.2)) ?_ ?_ ?_ ?_
  · intro p _ q _ h
    exact Prod.ext (add_right_cancel (Prod.ext_iff.mp h).1) (Prod.ext_iff.mp h).2
  · intro p hp
    rw [mem_coe,HasAntidiagonal.mem_antidiagonal] at hp ⊢
    rw [← hp]
    exact add_right_comm _ _ _
  · intro p hp hn
    have h₀ : p.1 j = 0 := by
      by_contra h
      refine hn ⟨(p.1-Finsupp.single j 1,p.2),?_,?_⟩
      · have hs : p.1-Finsupp.single j 1+Finsupp.single j 1 = p.1 :=
          tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr h))
        rw [mem_coe,HasAntidiagonal.mem_antidiagonal]
        refine (add_left_inj (Finsupp.single j 1)).mp ?_
        rw [← HasAntidiagonal.mem_antidiagonal.mp hp,add_right_comm]
        exact congrArg (·+p.2) hs
      · exact Prod.ext (tsub_add_cancel_of_le
          (Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr h))) rfl
    rw [h₀,Nat.cast_zero,zero_smul]
  · intro p _
    dsimp only
    rw [Finsupp.add_apply,Finsupp.single_eq_same,Nat.cast_add,Nat.cast_one]

end Algebra

theorem partial_blend (i : Fin r) (x y : Test) :
    seriesPartial i (blend x y) = blend (seriesPartial i x) y+blend x (seriesPartial i y) := by
  apply Series.ext
  intro d
  let F (p q : Fin r →₀ ℕ) := LocalTest.times (term p x) (term q y)
  have h₁ := antidiagonal_shift F d i
  have h₂ := antidiagonal_shift (fun p q => F q p) d i
  have s₁ := Finsupp.sum_antidiagonal_swap (d+Finsupp.single i 1) (fun p q => (p i:ℝ) • F q p)
  have s₂ := Finsupp.sum_antidiagonal_swap d (fun p q => ((p i:ℝ)+1) • F q (p+Finsupp.single i 1))
  replace h₂ := s₁.symm.trans (h₂.trans s₂)
  rw [map_add,LocalTest.blend_term,LocalTest.blend_term,seriesPartial,term_ofFn,LocalTest.blend_term,smul_sum]
  let E : Finset ((Fin r →₀ ℕ) × (Fin r →₀ ℕ)) := HasAntidiagonal.antidiagonal (d+Finsupp.single i 1)
  have h₃ : ∑ p ∈ E, ((d i:ℝ)+1) • F p.1 p.2 = ∑ p ∈ E, ((p.1 i:ℝ) • F p.1 p.2+(p.2 i:ℝ) • F p.1 p.2) := by
    refine sum_congr rfl fun p hp => ?_
    have h := congrArg (fun f : Fin r →₀ ℕ => ((f i:ℕ):ℝ)) (HasAntidiagonal.mem_antidiagonal.mp hp)
    simp only [Finsupp.add_apply,Finsupp.single_eq_same,Nat.cast_add,Nat.cast_one] at h
    rw [← h,add_smul]
  refine h₃.trans ((sum_add_distrib).trans ?_)
  rw [h₁]
  refine congrArg₂ (·+·) (sum_congr rfl fun p _ => ?_) (h₂.trans (sum_congr rfl fun p _ => ?_))
  · rw [seriesPartial,term_ofFn]
    exact ((congrArg (((p.1 i:ℝ)+1) • ·) (LocalTest.times_comm _ _)).trans
      (map_smul (LocalTest.multiply (term p.2 y)) _ _).symm).trans (LocalTest.times_comm _ _)
  · rw [seriesPartial,term_ofFn]
    exact (map_smul (LocalTest.multiply (term p.1 x)) _ _).symm

theorem partial_shift (i : Fin r) (y : Site) (x : Test) :
    seriesPartial i (linear (S y) x) = linear (S y) (seriesPartial i x) := by
  apply Series.ext
  intro d
  simp only [seriesPartial,term_linear,term_ofFn,map_smul]

variable (s) in
theorem partial_grouped {I : Type*} [DecidableEq I] (i : Fin r) {J : List I} (hJ : J.Nodup) (f : I → Test)
    (x : I → Site) : seriesPartial i (groupedSeries s J f x) =
      ∑ l ∈ J.toFinset, groupedSeries s J (Function.update f l (seriesPartial i (f l))) x := by
  induction J with
  | nil => exact seriesPartial_embed i _
  | cons l J ih =>
    obtain ⟨hl,hJ⟩ := List.nodup_cons.mp hJ
    have hc (g : Test) : groupedSeries s J (Function.update f l g) x = groupedSeries s J f x := by
      rw [groupedSeries,groupedSeries]
      refine congrArg _ (List.map_congr_left fun j hj => ?_)
      rw [Function.update_of_ne (by rintro rfl; exact hl hj)]
    rw [Product.groupedSeries_cons,partial_blend,partial_shift,ih hJ,List.toFinset_cons,
      sum_insert (by rwa [List.mem_toFinset]),Product.groupedSeries_cons,Function.update_self,hc,
      ← Pair.multiplySeries_apply (linear (S (x l)) (f l)),map_sum]
    refine congrArg (_+·) (sum_congr rfl fun j hj => ?_)
    rw [Product.groupedSeries_cons,Pair.multiplySeries_apply,
      Function.update_of_ne (by rintro rfl; exact hl (List.mem_toFinset.mp hj))]

theorem partial_slots {q : ℕ} (P : Fin (q+1) → Label s) (N : ℕ) (Y : Fin (q+1) → Site) (i : Fin r) :
    a.eval M (reading s.dynamics.Q (seriesPartial i (groupedSeries s (indices (q+1)) (Smooth.batch P N) Y))) =
      ∑ l, a.eval M (slotMap P l N Y (seriesPartial i ((P l).input N))) := by
  have hJ : (indices (q+1)).toFinset = univ := by
    ext l
    simp only [List.mem_toFinset,mem_univ,iff_true]
    exact (List.mem_ofFn' _ _).mpr ⟨l,rfl⟩
  rw [partial_grouped s i Product.indices_nodup,hJ,map_sum,map_sum]
  exact sum_congr rfl fun l _ => (slotMap_apply P l N Y _).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Response
end
