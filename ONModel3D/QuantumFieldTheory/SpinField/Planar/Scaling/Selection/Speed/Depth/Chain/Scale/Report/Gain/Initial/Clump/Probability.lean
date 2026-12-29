module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Clump.Transfer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Clump.Actual
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Clump.Actual
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A large enough wall makes the single-site cost suitable for the
simultaneous count of separated bad sites. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Clump

open MeasureTheory Finset Reference StatisticalMechanics
open Critical NonGaussian Stress Stress.Fixed
open Stress.Fixed.Construction.Mesh.Root
open Recovery.Layer.Band Recovery.Layer.Match Recovery.Letter Recovery.Letter.Restart Meet.Restart
open UniqueCFT.Report (Law)
open scoped Classical

local notation "Ω" => SpinConfiguration 2
local notation "free" => Recovery.Block.Compact.Cut.law

theorem free_bad {ν : ProbabilityMeasure Ω} (hν : IsFreeBoundaryState betaChi ν)
    {c : ℝ} (hc : 0 < c) :
    ∃ r₀ : ℕ, 1 ≤ r₀ ∧ ∃ δ > (0 : ℝ), ∀ {d : ℝ}, 0 < d → d ≤ δ →
      ∀ (r L : ℕ), r₀ ≤ r → 2 * r ≤ L → (r : ℝ) / (L : ℝ) ≤ d ^ c →
      ∀ (o : Site) (F : Observable), IsBoundedObservable F →
        DependsOn F (StatisticalMechanics.move o (box r) : Set Site) → (∀ σ, F σ ∈ Set.Icc (0 : ℝ) 1) →
        (∫ σ, F σ ∂ν.toMeasure) ≤ d ^ (3 / 8 : ℝ) →
      (∫ σ, F σ ∂(free (StatisticalMechanics.move o (box (4 * L)))).toMeasure) ≤ d ^ (1 / 6 : ℝ) := by
  let p := (3 / 16 : ℝ) / c
  have hp : 0 ≤ p := div_nonneg (by norm_num) hc.le
  obtain ⟨C, hC, r₀, hr₀, htr⟩ := free_probability hν hp
  refine ⟨r₀, hr₀, Real.exp (-(96 * C)), Real.exp_pos _, fun {d} hd hd₁ r L hr hL hratio o F hF hs hu hm => ?_⟩
  have hpow : ((r : ℝ) / (L : ℝ)) ^ p ≤ d ^ (3 / 16 : ℝ) := by
    refine (Real.rpow_le_rpow (by positivity) hratio hp).trans_eq ?_
    rw [← Real.rpow_mul hd.le]
    congr 1
    unfold p
    field_simp
  have hroot : Real.sqrt (∫ σ, F σ ∂ν.toMeasure) ≤ d ^ (3 / 16 : ℝ) := by
    refine (Real.sqrt_le_sqrt hm).trans_eq ?_
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hd.le]
    norm_num
  have hδ : d ^ (1 / 48 : ℝ) ≤ Real.exp (-(2 * C)) := by
    have hlog := Real.log_le_log hd hd₁
    rw [Real.log_exp] at hlog
    rw [Real.rpow_def_of_pos hd]
    apply Real.exp_le_exp.mpr
    linarith only [hlog]
  have hcharge : 2 * C * d ^ (1 / 48 : ℝ) ≤ 1 := calc
    _ ≤ (2 * C) * Real.exp (-(2 * C)) := mul_le_mul_of_nonneg_left hδ (by positivity)
    _ ≤ Real.exp (2 * C) * Real.exp (-(2 * C)) := by
      apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
      exact (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)
    _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  calc
    _ ≤ C * (((r : ℝ) / (L : ℝ)) ^ p + Real.sqrt (∫ σ, F σ ∂ν.toMeasure)) :=
      htr r L hr hL o F hF hs hu
    _ ≤ C * (d ^ (3 / 16 : ℝ) + d ^ (3 / 16 : ℝ)) :=
      mul_le_mul_of_nonneg_left (add_le_add hpow hroot) hC.le
    _ = (2 * C * d ^ (1 / 48 : ℝ)) * d ^ (1 / 6 : ℝ) := by
      rw [mul_assoc, ← Real.rpow_add hd]
      norm_num
      ring
    _ ≤ _ := mul_le_of_le_one_left (Real.rpow_nonneg hd.le _) hcharge

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]

private theorem draw_local (U : Reference.Sensor Ω A) (ν : ProbabilityMeasure Ω)
    (V : Finset Site) (E : Set (↥V → A)) :
    (U.draw ν).toMeasure.real (cylinder V E) = ∫ σ, localMass U V E σ ∂ν.toMeasure := by
  have h := draw_product U ν ({()} : Finset Unit) (fun _ => V) (fun _ => E)
    (fun _ _ _ _ h => (h (Subsingleton.elim _ _)).elim)
  have he : (⋂ _i ∈ ({()} : Finset Unit), cylinder (α := fun _ : Site => A) V E) =
      cylinder (α := fun _ : Site => A) V E := by
    ext x
    simp only [Set.mem_iInter]
    exact ⟨fun h => h () (mem_singleton_self ()), fun h _ _ => h⟩
  rw [he] at h
  simpa only [prod_singleton] using h

theorem crowded_enlarged {ν : ProbabilityMeasure Ω} (hν : IsFreeBoundaryState betaChi ν)
    {c : ℝ} (hc : 0 < c) :
    ∃ C > (0 : ℝ), ∃ r₀ : ℕ, 1 ≤ r₀ ∧ ∃ δ > (0 : ℝ),
      ∀ {d : ℝ}, 0 < d → d ≤ δ →
      ∀ {l b : ℕ} (P : Recovery.Letter.Sensor A 0 l) (L : ℕ)
        (I : Finset Site) (E : ∀ i, Set (↥(StatisticalMechanics.move i (box b)) → A))
        (s : ℝ) (K : ℕ),
        r₀ ≤ Tree.combine b l → 2 * Tree.combine b l ≤ L →
        (Tree.combine b l : ℝ) / (L : ℝ) ≤ d ^ c →
        8 * (L : ℝ) < (Block.width l : ℝ) * s →
        (∀ i ∈ I, ((reading P).draw ν).toMeasure.real (cylinder (StatisticalMechanics.move i (box b)) (E i)) ≤
          d ^ (3 / 8 : ℝ)) →
      ((reading P).draw ν).toMeasure.real
        (crowded I s K (fun i => cylinder (StatisticalMechanics.move i (box b)) (E i))) ≤
          ((I.card : ℝ) * (C * d ^ (1 / 6 : ℝ))) ^ K := by
  obtain ⟨r₀, hr₀, δ, hδ, hfree⟩ := free_bad hν hc
  obtain ⟨C, hC, hbound⟩ := crowded_draw (A := A) hν
  refine ⟨C, zero_lt_one.trans_le hC, r₀, hr₀, δ, hδ,
    fun {d} hd hd' {l b} P L I E s K hr hL hratio hsep hmass => ?_⟩
  have hrad : 1 ≤ L := by omega
  have hw : 0 < (Block.width l : ℝ) := Nat.cast_pos.mpr (Block.width_pos _)
  have hrL : (Tree.combine b l : ℝ) ≤ (L : ℝ) := Nat.cast_le.mpr (by omega)
  have hlb : (b : ℝ) * (Block.width l : ℝ) ≤ (L : ℝ) := by
    have he : (Tree.combine b l : ℝ) = (b : ℝ) * (Block.width l : ℝ) + l := by
      simp [Tree.combine]
    linarith only [hrL, he, Nat.cast_nonneg (α := ℝ) l]
  have hsmall : 2 * (b : ℝ) < s := by
    apply (mul_lt_mul_iff_right₀ hw).mp
    linarith only [hsep, hlb, Nat.cast_nonneg (α := ℝ) L]
  apply hbound (reading P) I (fun i => StatisticalMechanics.move i (box b)) E
    (Block.center 0 l) (fun _ => L) s _ K (Real.rpow_nonneg hd.le _) (fun _ _ => hrad)
  · intro Q _ hQ
    refine ⟨fun _ hx _ hy hxy => disjoint_of_far (hsmall.trans_le (hQ hx hy hxy)), ?_⟩
    intro x hx y hy hxy
    apply disjoint_of_far
    rw [Block.center_dist, ← dist_eq_norm, Nat.cast_mul, Nat.cast_ofNat]
    exact (show 2 * (4 * (L : ℝ)) < _ by linarith only [hsep]).trans_le
      (mul_le_mul_of_nonneg_left (hQ hx hy hxy) hw.le)
  · intro i _
    apply localMass_depends P
    intro j hj
    exact (tile_region hj).trans (Finset.map_subset_map.mpr (Critical.Cut.box_subset (by omega)))
  · intro i hi
    let V := StatisticalMechanics.move i (box b)
    let F := localMass (reading P) V (E i)
    have hb : IsBoundedObservable F := ⟨localMass_measurable (reading P) V (E i),
      1, fun σ => (abs_of_nonneg (localMass_unit (reading P) V (E i) σ).1).trans_le
        (localMass_unit (reading P) V (E i) σ).2⟩
    refine hfree hd hd' (Tree.combine b l) L hr hL hratio (Block.center 0 l i) F
      hb (localMass_depends P V (E i) (fun _ => tile_region))
      (localMass_unit (reading P) V (E i)) ?_
    exact (draw_local (reading P) ν V (E i)).ge.trans (hmass i hi)

theorem crowded_actual_enlarged {ν : ProbabilityMeasure Ω} {S : LatticeFamily}
    {J : Type} [Fintype J] {q r m : ℕ} {ψ : RealTest} {f : Piece.Row q r → RealTest}
    {R : Tag.Vector (Piece.Row q r) → Law A} {e : Tag.Gain}
    {ε d₀ c : ℝ} (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : Tag.Fits ν ε f R e d₀) (hψ : Stair.Interior ψ)
    (freq : ℝ) (g : J → RealTest) (z t : ℝ) (L : ℕ) (hc : 0 < c) :
    ∃ C > (0 : ℝ), ∃ r₀ : ℕ, 1 ≤ r₀ ∧ ∃ δ > (0 : ℝ),
      ∀ {d : ℝ}, 0 < d → d ≤ δ →
      ∀ (n b W K : ℕ) (I : Finset Site)
        (E : ∀ i, Set (↥(StatisticalMechanics.move i (box b)) → A × Tag.Bits)) (s : ℝ),
        let l := radius m L n
        r₀ ≤ Tree.combine b l → 2 * Tree.combine b l ≤ W →
        (Tree.combine b l : ℝ) / (W : ℝ) ≤ d ^ c →
        8 * (W : ℝ) < (Block.width l : ℝ) * s →
        (∀ i ∈ I, (letters hν S h ψ freq g m z t L n).toMeasure.real
          (cylinder (StatisticalMechanics.move i (box b)) (E i)) ≤ d ^ (3 / 8 : ℝ)) →
      (letters hν S h ψ freq g m z t L n).toMeasure.real
        (crowded I s K (fun i => cylinder (StatisticalMechanics.move i (box b)) (E i))) ≤
          ((I.card : ℝ) * (C * d ^ (1 / 6 : ℝ))) ^ K := by
  obtain ⟨C, hC, r₀, hr₀, δ, hδ, hb⟩ := crowded_enlarged (A := A × Tag.Bits) hν hc
  refine ⟨C, hC, r₀, hr₀, δ, hδ,
    fun {d} hd hd' n b W K I E s hr hW hratio hsep hmass => ?_⟩
  rw [← actual_draw hν hS h hψ freq g z t L n]
  refine hb hd hd' _ W I E s K hr hW hratio hsep ?_
  rw [actual_draw hν hS h hψ freq g z t L n]
  exact hmass

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Clump
end
