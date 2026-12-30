module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Filter.Table.Smooth
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.Positivity

/-! Reachable low projections form a finite-dimensional real subspace.
One family of lattice readings therefore suffices for every target of
bounded norm, with one common prediction budget. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.WallFilter.Table

open Filter Set Stress.Fixed
open Equator.Peak.Wall
open Equator.Peak.Wall.Width (output)
open Selection.Threshold (Fiber)
open Thermal.Exclusion.Detection.Mixing (Priced factor_mono borel_norm)
open Thermal.Exclusion.Detection.Positive.Cross (Frame)
open Thermal.Dose.Transport.Physical (Heats unitRadial)
open Thermal.Dose.Transport.Physical renaming radial → evolve
open UniqueCFT.Geometry.Wedge (Motion Flow)
open UniqueCFT.Entropy.PulseWord.Algebra (Conjugation)
open NonGaussian (betaChi)
open Thermal.Exclusion.Delete.Exterior (time_order radius_limit System)
open scoped Topology

variable {u : Ultrafilter ℕ} {P : Fiber} {C : Frame P (u : Filter ℕ)}
    {N q : ℕ → ℕ} {X Y : ℕ → Observable} {R : ℕ → ℝ} {a t U A : ℝ}
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {J : Conjugation H} {l : Flow (Motion H)} {p : ℝ → H →L[ℂ] H}
    {j : P.E →ₗᵢ[ℝ] H} {x y : H} {ν : Stress.Fixed.Construction.Mesh.Grid.Law}

open Roll (Fee)
open Thermal.Exclusion.Detection.Mixing (borel)
open WallFilter.Law (low low_self low_mem)
open scoped InnerProductSpace
attribute [local instance] InnerProductSpace.complexToReal

variable [CompleteSpace H] {Θ : Conjugation H} {B : ℝ}
local notation "T" => unitRadial J l p

def Prepared (C : Frame P (u : Filter ℕ)) (R : ℕ → ℝ) (j : P.E →ₗᵢ[ℝ] H)
    (J : Conjugation H) (l : Flow (Motion H)) (p : ℝ → H →L[ℂ] H) (a : ℝ)
    (hs : Levels (unitRadial J l p)) (U : ℝ) (x : H) : Prop :=
  ∃ X : ℕ → Observable, (∀ᶠ i in u, Fee (R i) U (X i)) ∧
    ∃ z, Represents C (fun i => ⌊R i⌋₊) j J l p a X z ∧ low hs z = x

variable {hs : Levels (unitRadial J l p)}

theorem Prepared.zero : Prepared C R j J l p a hs 0 0 := by
  refine ⟨fun _ => 0,.of_forall fun i => Fee.zero _,0,?_,map_zero _⟩
  intro t _
  rw [map_zero,← Ray.plane_apply,map_zero]
  refine ⟨0,map_zero _,fun q _ => ?_⟩
  have he (n : ℕ) : borel n (0 : Observable) = 0 := by
    have h : IsBoundedObservable 0 := .of_continuous continuous_const
    simpa only [zero_smul] using borel_smul h 0 n
  simp only [he,map_zero,dist_self,tendsto_const_nhds]

theorem Prepared.mono (h : Prepared C R j J l p a hs U x) (hu : U ≤ B) :
    Prepared C R j J l p a hs B x := by
  obtain ⟨X,hX,hx⟩ := h
  exact ⟨X,hX.mono fun _ hx => hx.mono hu,hx⟩

theorem Prepared.smul (h : Prepared C R j J l p a hs U x) (c : ℝ) :
    Prepared C R j J l p a hs (|c| * U) (c • x) := by
  obtain ⟨X,hX,z,hz,rfl⟩ := h
  refine ⟨_,hX.mono fun _ hi => hi.smul c,c • z,hz.smul (hX.mono fun _ hi => hi.bounded) c,?_⟩
  rw [ContinuousLinearMap.map_smul_of_tower]

theorem Prepared.add (h : Prepared C R j J l p a hs U x)
    (h' : Prepared C R j J l p a hs B y) :
    Prepared C R j J l p a hs (U+B) (x+y) := by
  obtain ⟨X,hX,z,hz,rfl⟩ := h
  obtain ⟨Y,hY,w,hw,rfl⟩ := h'
  refine ⟨fun i => X i+Y i,(hX.and hY).mono fun _ hi => hi.1.add hi.2,z+w,?_,map_add _ _ _⟩
  have hm := hw.smul (hY.mono fun _ hi => hi.bounded) (-1)
  simpa only [neg_one_smul,sub_neg_eq_add] using hz.sub hm (hX.mono fun _ hi => hi.bounded)
    (hY.mono fun _ hi => hi.bounded.smul _)

theorem Prepared.sum {ι : Type} {f : ι → H} {c : ι → ℝ}
    (h : ∀ i, Prepared C R j J l p a hs (c i) (f i)) (S : Finset ι) :
    Prepared C R j J l p a hs (∑ i ∈ S, c i) (∑ i ∈ S, f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => rw [Finset.sum_empty,Finset.sum_empty]; exact Prepared.zero
  | @insert i S hi ih => rw [Finset.sum_insert hi,Finset.sum_insert hi]; exact (h i).add ih

def reachable (C : Frame P (u : Filter ℕ)) (R : ℕ → ℝ) (j : P.E →ₗᵢ[ℝ] H)
    (J : Conjugation H) (l : Flow (Motion H)) (p : ℝ → H →L[ℂ] H) (a : ℝ)
    (hs : Levels (unitRadial J l p)) : Submodule ℝ H where
  carrier := {x | ∃ U ≥ (0:ℝ), Prepared C R j J l p a hs U x}
  zero_mem' := ⟨0,le_rfl,Prepared.zero⟩
  add_mem' := by
    rintro x y ⟨A,hA,hx⟩ ⟨B,hB,hy⟩
    exact ⟨_,add_nonneg hA hB,hx.add hy⟩
  smul_mem' := by
    rintro c x ⟨A,hA,hx⟩
    exact ⟨_,mul_nonneg (abs_nonneg _) hA,hx.smul c⟩

theorem finite : FiniteDimensional ℝ (reachable C R j J l p a hs) := by
  have hdim : FiniteDimensional ℂ (sublevel T 3) := hs.sublevel_finite _
  have ht : IsScalarTower ℝ ℂ (sublevel T 3) :=
    ⟨fun a b x => Subtype.ext (smul_assoc a b (x:H))⟩
  have hd : FiniteDimensional ℝ (sublevel T 3) :=
    @FiniteDimensional.trans ℝ ℂ (sublevel T 3) _ _ _ _ _ _ ht inferInstance hdim
  have : FiniteDimensional ℝ ((sublevel T 3).restrictScalars ℝ) := hd
  refine Submodule.finiteDimensional_of_le (S₂ := (sublevel T 3).restrictScalars ℝ) ?_
  rintro x ⟨_,_,_,_,z,_,rfl⟩
  exact low_mem hs z

theorem member (hg : Smoothed C R j Θ J l p a) (hx : x ∈ sublevel T 3)
    (hr : Θ.act x = x) : x ∈ reachable C R j J l p a hs := by
  let W := reachable C R j J l p a hs
  have : FiniteDimensional ℝ W := finite
  let F := (low hs).restrictScalars ℝ
  have hu : IsClosed ((W.comap F.toLinearMap) : Set H) :=
    W.isClosed_of_finiteDimensional.preimage F.continuous
  have he := hg _ hu (fun X U hU hX z hz => ⟨U,hU.le,X,hX,z,hz,rfl⟩) x hx hr
  change low hs x ∈ W at he
  rwa [low_self hs hx] at he

theorem uniform (hs : Levels T) (hg : Smoothed C R j Θ J l p a) (hB : 0 ≤ B) :
    ∃ D > (0:ℝ), ∀ x ∈ sublevel T 3, Θ.act x = x → ‖x‖ ≤ B → Prepared C R j J l p a hs D x := by
  let W := reachable C R j J l p a hs
  have : FiniteDimensional ℝ W := finite
  let e := stdOrthonormalBasis ℝ W
  choose c hc he using (fun i => show ∃ D ≥ (0:ℝ),
    Prepared C R j J l p a hs D (e i).val from (e i).property)
  refine ⟨(∑ i, B*c i)+1,add_pos_of_nonneg_of_pos
    (Finset.sum_nonneg fun i _ => mul_nonneg hB (hc i)) one_pos,fun x hx hr hb => ?_⟩
  let z : W := ⟨x,member hg hx hr⟩
  have hp (i) : Prepared C R j J l p a hs (B*c i) (⟪e i,z⟫_ℝ • (e i).val) := by
    refine ((he i).smul _).mono (mul_le_mul_of_nonneg_right ?_ (hc i))
    exact (abs_real_inner_le_norm _ _).trans (by rw [e.norm_eq_one,one_mul]; exact hb)
  have hv := Prepared.sum hp Finset.univ
  have heq : (∑ i, ⟪e i,z⟫_ℝ • (e i).val) = x := by
    simpa only [Submodule.coe_sum,Submodule.coe_smul] using congrArg Subtype.val (e.sum_repr' z)
  rw [heq] at hv
  exact hv.mono (le_add_of_nonneg_right one_pos.le)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.WallFilter.Table
end
