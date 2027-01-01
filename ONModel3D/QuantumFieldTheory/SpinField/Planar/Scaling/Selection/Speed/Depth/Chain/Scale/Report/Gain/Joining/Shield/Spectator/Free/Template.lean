module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Free.Atom
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A fixed clean polynomial admits one local replacement constant on all its translated dilates, even when its points are arbitrarily close to the template boundary. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Free

open QFTInfra.Foundation Critical NonGaussian MeasureTheory Filter Network Finset
open Equator.Rigid (normalizedKernel normalizedLaw axialUnit Measured)
open Stress (position)
open Stress.Fixed (Observable IsBoundedObservable)
open Recovery.Strong.Exterior (Cylinder)
open Network.Diagram (Shape Data Branch Leg Chain first last center size Valid endpoints marks)
open Mobius (Table Ball)
open Mobius.Table (Clean Moved Mesh Priced Kit tree kids extent)
open scoped Topology Classical

variable {ν : Collision.State} {S : LatticeFamily} {p : RealTest} {Q : FieldLaw 2}
    {hν : IsFreeBoundaryState betaChi ν} {A B Δ D H q : ℝ} {s : Shape} {x : Data s}
    {κ : Type} [Fintype κ] {k : Kit κ} {O : Set (Point 2)}

variable {T W : Table} {U V : Set (Point 2)} {M N : ℝ}

open Critical.Interaction (UnitTwoPoint)
open Zoom (lens lens_limit lens_grows point_bound)
open Mobius.Table (zoom unit word clean_induction)
open Stress.Geometry (radius_smul)
open MvPolynomial (X smul_eq_C_mul)
variable {v c : Point 2} {R r : ℝ}

private theorem room {I : Finset (Fin 2 × Point 2)} (h : ∀ i ∈ I, i.2 ∈ Ball 0 r)
    (hi : Set.InjOn Prod.snd (I : Set (Fin 2 × Point 2))) :
    ∃ t > (0 : ℝ), (∀ i ∈ I, t + QFTInfra.Foundation.radius i.2 < r) ∧
      ∀ i ∈ I, ∀ j ∈ I, i ≠ j → t + t < QFTInfra.Foundation.radius (i.2 - j.2) := by
  have h₀ : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have h₁ : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ i ∈ I, t + QFTInfra.Foundation.radius i.2 < r := by
    refine (Finset.eventually_all I).mpr fun i hi => ?_
    refine (h₀.add_const _).eventually_lt_const ?_
    have hr : QFTInfra.Foundation.radius (i.2 - 0) < r := h i hi
    rwa [zero_add,← sub_zero i.2]
  have h₂ : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ i ∈ I, ∀ j ∈ I, i ≠ j →
      t+t < QFTInfra.Foundation.radius (i.2 - j.2) := by
    refine (Finset.eventually_all I).mpr fun i hx => (Finset.eventually_all I).mpr fun j hy => ?_
    by_cases he : i = j
    · exact .of_forall fun _ hne => (hne he).elim
    have hn : i.2 ≠ j.2 := fun H => he (hi hx hy H)
    exact ((h₀.add h₀).eventually_lt_const
      (by rw [add_zero]; exact Stress.Geometry.radius_pos (sub_ne_zero.mpr hn))).mono fun _ hg _ => hg
  have ht : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  exact (ht.and (h₁.and h₂)).exists

theorem scaled_word (hK : ∀ (d : Fin 2) (v : Point 2) (r : ℝ), 0 < r →
      Replaced hν S p Q (r^Δ • X (d,v)) (Ball v r) M)
    (hM : 0 ≤ M) {I : Finset (Fin 2 × Point 2)} (h : ∀ i ∈ I, i.2 ∈ Ball 0 r)
    (hi : Set.InjOn Prod.snd (I : Set (Fin 2 × Point 2))) :
    ∃ L ≥ (0:ℝ), ∀ (v : Point 2) (R : ℝ), 0 < R →
      Replaced hν S p Q (zoom Δ v R (word I)) (Ball v (R*r)) L := by
  obtain ⟨t,ht,hf,hs⟩ := room h hi
  let K := |(t^Δ)⁻¹| * M
  refine ⟨∏ _i ∈ I, K,prod_nonneg fun _ _ => mul_nonneg (abs_nonneg _) hM,fun v R hR => ?_⟩
  let c (i : Fin 2 × Point 2) := v + R • i.2
  let U (i : Fin 2 × Point 2) := Ball (c i) (R*t)
  have hd (i) (hi : i ∈ I) (j) (hj : j ∈ I) (hn : i ≠ j) : Disjoint (U i) (U j) := by
    refine Set.disjoint_left.mpr fun y hy hz => ?_
    have he := Mobius.radius_sub_le (c i) y (c j)
    rw [Mobius.radius_comm (c i) y] at he
    have hx := he.trans_lt (add_lt_add (show QFTInfra.Foundation.radius (y - c i) < R*t from hy)
      (show QFTInfra.Foundation.radius (y - c j) < R*t from hz))
    unfold c at hx
    rw [add_sub_add_left_eq_sub,← smul_sub,radius_smul hR.le,← mul_add] at hx
    exact ((mul_lt_mul_of_pos_left (hs i hi j hj hn) hR).asymm hx)
  have hu : (⋃ i ∈ I, U i) ⊆ Ball v (R*r) := by
    refine Set.iUnion₂_subset fun i hi y hy => ?_
    have hp := Mobius.radius_sub_le y (c i) v
    have hm : QFTInfra.Foundation.radius (c i - v) = R * QFTInfra.Foundation.radius i.2 := by
      unfold c
      rw [add_sub_cancel_left,radius_smul hR.le]
    rw [hm] at hp
    refine hp.trans_lt (lt_trans (add_lt_add_left
      (show QFTInfra.Foundation.radius (y-c i) < R*t from hy) _) ?_)
    rw [← mul_add]
    exact mul_lt_mul_of_pos_left (hf i hi) hR
  rw [Table.word,map_prod]
  refine (Replaced.prod I (V := U) (C := fun _ => K) hd (fun i _ => ?_)).mono hu le_rfl
  have hp := (hK i.1 (c i) (R*t) (mul_pos hR ht)).smul (t^Δ)⁻¹
  rw [smul_smul,Real.mul_rpow hR.le ht.le,mul_left_comm,
      inv_mul_cancel₀ (Real.rpow_pos_of_pos ht Δ).ne',mul_one] at hp
  rw [zoom,Table.push_X,← smul_eq_C_mul]
  exact hp

theorem scaled (hS : IsRawField S) (hp : p ≠ 0) (hw : Measured ν S p)
    (hQ : Q ∈ clusterLaws ν S p) (hU : UnitTwoPoint (normalizedKernel Q) Δ)
    (hT : T ∈ Clean (Ball 0 r)) :
    ∃ L ≥ (0:ℝ), ∀ (v : Point 2) (R : ℝ), 0 < R →
      Replaced hν S p Q (zoom Δ v R T) (Ball v (R*r)) L := by
  obtain ⟨K,hK,h⟩ := atom hν hS hp hw hQ hU
  refine clean_induction (p := fun T => ∃ L ≥ (0:ℝ), ∀ (v : Point 2) (R : ℝ), 0 < R →
    Replaced hν S p Q (zoom Δ v R T) (Ball v (R*r)) L) hT
    (fun _ hs hi => scaled_word h (zero_le_one.trans hK) hs hi) ?_ ?_ ?_
  · exact ⟨0,le_rfl,fun _ _ _ => by rw [map_zero]; exact .zero⟩
  · rintro W Z ⟨L,hL,h₁⟩ ⟨K,hK,h₂⟩
    refine ⟨L+K,add_nonneg hL hK,fun v R hR => ?_⟩
    rw [map_add]
    exact (h₁ v R hR).add (h₂ v R hR)
  rintro a W ⟨L,hL,h₁⟩
  refine ⟨|a| * L,mul_nonneg (abs_nonneg _) hL,fun v R hR => ?_⟩
  rw [map_smul]
  exact (h₁ v R hR).smul _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Free
end
