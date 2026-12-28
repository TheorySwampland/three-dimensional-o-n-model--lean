module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Letter.Quantize.Height
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Letter.Quantize.Grid
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Letter.Quantize.Uniform

/-! A single plan quantizes the independent heights on every tile
and the individual Gaussian coordinates. It retains its resolution
on arbitrary products of tiles. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Letter.Quantize

open MeasureTheory UniqueCFT.Geometry.Sector.Level.Mesh

structure Plan (H : Type) [MeasurableSpace H] {E : Type} [MeasurableSpace E] (π : Measure E) where
  height : E → H
  measurable : Measurable height
  positive : ∀ h, 0 < π (height ⁻¹' {h})
  m : ℕ
  size : 0 < m

namespace Plan

variable {E H : Type} [MeasurableSpace E] [MeasurableSpace H] {π : Measure E} (P : Plan H π)

abbrev Alphabet (I : Type) := H × (I → Index P.m)

def partition (I : Type) [Fintype I] : Partition (P.Alphabet I) I π where
  word p := (P.height p.1,Grid.read P.m p.2)
  measurable := (P.measurable.comp measurable_fst).prodMk
    ((Grid.measurable_read _).comp measurable_snd)
  positive := by
    rintro ⟨h,w⟩
    have he : (fun p : E × (I → ℝ) => (P.height p.1,Grid.read P.m p.2)) ⁻¹' {(h,w)} =
        (P.height ⁻¹' {h}) ×ˢ (Grid.read P.m ⁻¹' {w}) := by
      ext p
      simp only [Set.mem_preimage,Set.mem_singleton_iff,Set.mem_prod,Prod.mk.injEq]
    rw [he,Measure.prod_prod]
    exact ENNReal.mul_pos (P.positive h).ne' (Grid.volume_pos P.size w).ne'

variable [IsProbabilityMeasure π]

def power (B : Type) [Fintype B] : Plan (B → H) (Measure.pi fun _ : B => π) where
  height e := P.height ∘ e
  measurable := Measurable.of_eval fun i => P.measurable.comp (measurable_pi_apply i)
  positive := by
    intro h
    have he : (fun e : B → E => P.height ∘ e) ⁻¹' {h} =
        Set.univ.pi (fun b => P.height ⁻¹' {h b}) := by
      ext e
      simp only [Set.mem_preimage,Set.mem_singleton_iff,Set.mem_univ_pi,funext_iff,
        Function.comp_apply]
    rw [he,Measure.pi_pi]
    exact pos_of_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ => (P.positive _).ne')
  m := P.m
  size := P.size

variable [MetricSpace E] {R d : ℝ}

def Accurate (R d : ℝ) : Prop :=
  (∀ x y, P.height x = P.height y → dist x y < d) ∧
    R + 1 < (P.m : ℝ) ∧ (P.m : ℝ)⁻¹ < d

variable {P}

theorem Accurate.power (h : P.Accurate R d) (B : Type) [Fintype B] :
    (P.power B).Accurate R d := by
  refine ⟨fun x y hxy => ?_,h.2⟩
  have hd : 0 < d := lt_of_le_of_lt (by positivity) h.2.2
  exact (dist_pi_lt_iff hd).mpr fun i => h.1 _ _ (congrFun hxy i)

omit [IsProbabilityMeasure π] in
theorem Accurate.close (h : P.Accurate R d) {I : Type} [Fintype I]
    (p q : E × (I → ℝ)) (hpq : (P.partition I).word p = (P.partition I).word q)
    (hq : ‖q.2‖ ≤ R) : dist p q < d := by
  rw [Prod.dist_eq]
  exact max_lt (h.1 _ _ (congrArg Prod.fst hpq))
    ((Grid.dist_le P.size h.2.1 hq (congrArg Prod.snd hpq)).trans_lt h.2.2)

theorem exists_accurate [CompactSpace E] [BorelSpace E]
    (π : Measure E) [IsProbabilityMeasure π] [Measure.IsOpenPosMeasure π]
    (hR : 0 < R) (hd : 0 < d) :
    ∃ (S : Finset E) (P : Plan ↥S π), P.Accurate R d := by
  obtain ⟨S,u,hu,hu',he⟩ := Quantize.height π hd
  obtain ⟨m,hm⟩ := exists_nat_gt (max (R + 1) d⁻¹)
  obtain ⟨h₁,h₂⟩ := max_lt_iff.mp hm
  have h : 0 < (m : ℝ) := (by positivity : 0 < R + 1).trans h₁
  exact ⟨S,⟨u,hu,hu',m,Nat.cast_pos.mp h⟩,he,h₁,(inv_lt_comm₀ h hd).mpr h₂⟩

end Plan

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Letter.Quantize
end
