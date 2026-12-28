module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Letter.Bump

/-! The magnetic coordinates before the volume correction of a
projection cell have an absolute first moment at most one. This
estimate is uniform in the chosen smooth cutoffs. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Letter.Bump

open MeasureTheory StatisticalMechanics Critical NonGaussian Scaling
open StatisticalMechanics.PhaseDiagram.Pressure (box_card)
open Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Mesh.Root
open Piece (Row Vector)
open Change (free)
open UniqueCFT.Report (Law)
local notation "Ω" => SpinConfiguration 2

variable {ν : ProbabilityMeasure Ω} {q r L : ℕ} {c i v : Site} {t : ℝ}
    {f : Row q r → RealTest} {S : LatticeFamily}

def raw (ν : ProbabilityMeasure Ω) (c : Site) (L : ℕ) (f : Row q r → RealTest)
    (i : Site) (σ : Ω) : Vector q r :=
  fun k => Signal.field (Piece.cell c L i k.1)
    (fun x => unit ν L 1 * f k.1 (point c L i x)) k.2 σ

theorem raw_continuous (ν : ProbabilityMeasure Ω) (c : Site) (L : ℕ)
    (f : Row q r → RealTest) (i : Site) : Continuous (raw ν c L f i) :=
  continuous_pi fun _ => Signal.continuous_field _ _ _

theorem normalize (ν : ProbabilityMeasure Ω) (c : Site) (L : ℕ)
    (f : Row q r → RealTest) (i : Site) (σ : Ω) :
    factor (radius q r) • raw ν c L f i σ = read ν c L f i σ := by
  funext k
  simp only [Pi.smul_apply,smul_eq_mul,raw,read,Signal.field,Finset.mul_sum,unit,one_mul,mul_assoc]

theorem raw_eq (ν : ProbabilityMeasure Ω) (hS : IsRawField S) (hf : Shape t f)
    (hq : 0 < q) (hr : 0 < r) (L : ℕ) (σ : Ω) (i : Site) :
    raw ν 0 L f i σ = fun k => scale ν L *
        S (mesh L) σ (translate i (componentTest (N := 2) k.2 (f k.1))) := by
  have hh := (factor_pos (radius_pos hq hr)).ne'
  apply smul_right_injective (Vector q r) hh
  exact (normalize ν 0 L f i σ).trans (sample ν hS hf hq hr L i σ).symm

def reader {A : Type} [Fintype A] (ν : ProbabilityMeasure Ω) (c : Site) (L : ℕ)
    (f : Row q r → RealTest) (R : Vector q r → Law A)
    (hR : ∀ a, Continuous fun u => (R u).mass a) : Sensor A c L where
  read σ i := R (raw ν c L f i σ)
  measurable i a := ((hR a).comp (raw_continuous ν c L f i)).measurable
  support i a σ τ h := by
    refine congrArg (fun u => (R u).mass a) (show raw ν c L f i σ = raw ν c L f i τ from ?_)
    funext k
    exact Signal.field_dependsOn (Piece.cell c L i k.1)
      (fun x => unit ν L 1 * f k.1 (point c L i x)) k.2
        (fun x hx => h x (Piece.subset_tile hx))

theorem raw_mean (hν : IsFreeBoundaryState betaChi ν) (hf : Shape t f)
    (hi : i ∈ move v (box 3)) (c : Site) (L : ℕ) (k : Row q r × Fin 2) :
    (∫ σ, |raw ν c L f i σ k| ∂(free c L v).toMeasure) ≤ 1 := by
  let U := Piece.cell c L i k.1
  have hs : U ⊆ Block.tile c L i := Piece.subset_tile
  have hL : U ⊆ move (Block.center c L v) (box (20 * Block.width L)) := by
    have hm : U ⊆ Block.ball c L v 3 := fun x hx =>
      Block.mem_ball.mpr (by rw [Block.mem_tile.mp (hs hx)]; exact hi)
    exact (hm.trans (Block.Band.ball_subset_domain (by decide : 3 ≤ 4))).trans
      (Finset.map_subset_map.mpr (Cut.box_subset (by omega)))
  have he : ratio L U ≤ 1 := by
    have hh : U.card ≤ (Block.width L)^3 := by
      simpa only [Block.tile,move,Finset.card_map,box_card,Block.width] using
        Finset.card_le_card hs
    rw [ratio,div_le_iff₀ (by exact pow_pos (Nat.cast_pos.mpr (Block.width_pos _)) _),one_mul]
    exact_mod_cast hh
  rw [free,Block.Band.law_eq]
  refine (thin hν hs hL zero_le_one (w := fun x => unit ν L 1 * f k.1 (point c L i x))
    (fun x _ => ?_) k.2).trans ?_
  · have hu := unit_nonneg ν L zero_le_one
    obtain ⟨ha,hb⟩ := hf.bounded k.1 (point c L i x)
    rw [abs_mul,abs_of_nonneg hu,abs_of_nonneg ha]
    exact mul_le_of_le_one_right hu hb
  rw [one_mul]
  exact (Real.sqrt_le_sqrt he).trans_eq Real.sqrt_one

theorem raw_moment (hν : IsFreeBoundaryState betaChi ν) (hf : Shape t f)
    (hi : i ∈ move v (box 3)) (c : Site) (L : ℕ) :
    (∫ σ, ‖raw ν c L f i σ‖ ∂(free c L v).toMeasure) ≤ Fintype.card (Row q r × Fin 2) := by
  let Y := raw ν c L f i
  let μ := (free c L v).toMeasure
  have ht := raw_continuous ν c L f i
  have hu (k : Row q r × Fin 2) (_ : k ∈ Finset.univ) :
      Integrable (fun σ => |Y σ k|) μ :=
    ((continuous_apply k).comp ht).abs.integrable_of_hasCompactSupport (.of_compactSpace _)
  refine (integral_mono (ht.norm.integrable_of_hasCompactSupport (.of_compactSpace _))
    (integrable_finsetSum _ hu) ?_).trans ?_
  · intro σ
    refine (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _)).mpr fun k => ?_
    rw [Real.norm_eq_abs]
    exact Finset.single_le_sum (f := fun j => |Y σ j|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ k)
  rw [integral_finsetSum _ hu]
  exact (Finset.sum_le_card_nsmul _ _ 1 (fun k _ => raw_mean hν hf hi c L k)).trans_eq
    (by rw [Finset.card_univ,nsmul_eq_mul,mul_one])

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Letter.Bump
end
