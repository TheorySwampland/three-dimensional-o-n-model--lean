module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Mixed.Defect

/-! The planar contraction is linear in an additional arbitrary magnetic direction,
or in the direction of the well when the other labels are planar. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Mixed

open Filter MeasureTheory
open Tensor (point corner)
open QuantumFieldTheory.SpinField.OrderedPhase.Newton (Space)
open Selector
open Selector.Circle (skew skew_bounds look)
open QFTInfra.LatticeMaximalCorrelation (Normal)
open scoped Topology ComplexConjugate

variable {N : ℕ+} {i j : Fin N} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {R : ℕ} {f g h : Fin N → ℝ} {W : List (Label N)}

theorem Planar.cons {d : Label N} (hW : Planar g W) (hd : d.dir = g ∨ d.dir = -g) :
    Planar g (d :: W) := by
  intro e he
  rcases List.mem_cons.mp he with rfl | he
  · exact hd
  · exact hW _ he

theorem Planar.relic (hW : Planar g W) (b : Bool) (x : Site) :
    Planar g (Mixed.relic b g x ++ W) := by
  cases b
  · exact hW
  · exact hW.cons (d := leg g x) (.inl rfl)

theorem Context.plane_probe (H : Context i j β ν)
    (hf : ∑ a ∈ Finset.univ.erase i, f a ^ 2 ≤ 1) (hg : ∑ a ∈ Finset.univ.erase i, g a ^ 2 = 1)
    (hW : Planar g W) (w : Site →₀ ℝ) :
    probe i j ν R f W w = (1 - ratio i f g) * probe i j ν R g W w +
      ratio i f g * probe i j ν R (-g) W w := by
  simp only [probe_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [H.plane hf hg hW]
  ring

theorem multiplier_plane (hg : ∑ a ∈ Finset.univ.erase i, g a ^ 2 = 1)
    (b : Bool) (f : Fin N → ℝ) :
    multiplier i j ν R b f g = (1 - ratio i f g) * multiplier i j ν R b g g +
      ratio i f g * multiplier i j ν R b (-g) g := by
  simp only [multiplier,skew_unit hg,skew_opposite hg,ratio]
  ring

theorem Context.axis_well (H : Context i j β ν)
    (hf : ∑ a ∈ Finset.univ.erase i, f a ^ 2 ≤ 1) (hg : ∑ a ∈ Finset.univ.erase i, g a ^ 2 = 1)
    (hW : Planar g W) (b : Bool) (w : Site →₀ ℝ) (x : Site) :
    defect i j ν R b f g w x W = (1 - ratio i f g) * defect i j ν R b g g w x W +
      ratio i f g * defect i j ν R b (-g) g w x W := by
  rw [defect,H.plane_probe hf hg (hW.cons (.inl rfl)),multiplier_plane hg]
  unfold defect
  ring

theorem Context.axis_outer (H : Context i j β ν)
    (hh : ∑ a ∈ Finset.univ.erase i, h a ^ 2 ≤ 1) (hg : ∑ a ∈ Finset.univ.erase i, g a ^ 2 = 1)
    (hW : Planar g W) (hf : f = g ∨ f = -g) (b : Bool) (w : Site →₀ ℝ) (x y : Site) :
    defect i j ν R b f g w x (leg h y :: W) =
      (1 - ratio i h g) * defect i j ν R b f g w x (leg g y :: W) +
        ratio i h g * defect i j ν R b f g w x (leg (-g) y :: W) := by
  let d : Label N := ⟨b,g,x⟩
  have h1 : probe i j ν R f (d :: leg h y :: W) w =
      (1 - ratio i h g) * probe i j ν R f (d :: leg g y :: W) w +
        ratio i h g * probe i j ν R f (d :: leg (-g) y :: W) w := by
    simp only [probe_sum,Finset.mul_sum,← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ => ?_
    have he (a : Fin N → ℝ) : mean i j ν R (leg f u :: d :: leg a y :: W) =
        mean i j ν R (leg a y :: leg f u :: d :: W) := mean_perm
      ((List.Perm.cons _ (List.Perm.swap _ _ _)).trans (List.Perm.swap _ _ _))
    rw [he,he,he,H.plane hh hg ((hW.cons (.inl rfl)).cons hf)]
    ring
  have h2 (a : Fin N → ℝ) : mean i j ν R (relic b g x ++ leg a y :: W) =
      mean i j ν R (leg a y :: (relic b g x ++ W)) := by
    cases b
    · rfl
    · exact mean_perm (List.Perm.swap _ _ _)
  simp only [defect,h2]
  rw [h1,H.plane hh hg (hW.relic b x)]
  ring

/-- A linear combination of two errors vanishing in the same limit. -/
theorem combine {a b : ℕ → ℝ} (ha : Tendsto a atTop (𝓝 0)) (hb : Tendsto b atTop (𝓝 0))
    (r : ℝ) : Tendsto (fun R => (1 - r) * a R + r * b R) atTop (𝓝 0) := by
  simpa only [mul_zero,zero_add] using (ha.const_mul (1 - r)).add (hb.const_mul r)

theorem Context.axis_all (H : Context i j β ν)
    (hf : ∑ a ∈ Finset.univ.erase i, f a ^ 2 ≤ 1) (hg : ∑ a ∈ Finset.univ.erase i, g a ^ 2 = 1)
    {p : Space} {r ε : ℝ} {L : ℕ} (V : List (Bool × Bool × Space))
    (hε : 0 < ε) (hr : 2 * ε ≤ r) (hF : Free p r (V.map piece))
    (hV : Clear (V.map piece)) (hL : ‖p‖ + r < L) (b : Bool) :
    Tendsto (fun R => defect i j ν R b f g (shell L ε p R) (corner R p)
      ((places V R).map (tint g))) atTop (𝓝 0) := by
  have ht := H.defect_planar hg V hε hr hF hV hL b
  refine (combine (ht true) (ht false) (ratio i f g)).congr fun R => ?_
  symm
  refine H.axis_well hf hg ?_ _ _ _
  intro d hd
  obtain ⟨e,_,rfl⟩ := List.mem_map.mp hd
  simp only [tint,orient]
  split_ifs <;> simp


end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Mixed
end
