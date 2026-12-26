module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Mixed.Extract
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Residue.Rule

/-! The contraction error of a single magnetic well at another label.
In a planar test it vanishes by the one-plane residue laws. -/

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
  {L R : ℕ} {f g : Fin N → ℝ} {p : Space} {ε r : ℝ}

/-- Removing one copy of the target. -/
def relic (b : Bool) (g : Fin N → ℝ) (x : Site) : List (Label N) :=
  if b then [leg g x] else []

def multiplier (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) (R : ℕ)
    (b : Bool) (f g : Fin N → ℝ) :=
  skew i f g * if b then coefficient i j ν R else 1

/-- The error in contracting a magnetic test `w` against a single label at `x`,
with a remaining word `W`. -/
def defect (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) (R : ℕ)
    (b : Bool) (f g : Fin N → ℝ) (w : Site →₀ ℝ) (x : Site) (W : List (Label N)) :=
  probe i j ν R f (⟨b,g,x⟩ :: W) w -
    multiplier i j ν R b f g * mean i j ν R (relic b g x ++ W)

def piece (v : Bool × Bool × Space) : Piece :=
  if v.1 then .pole v.2.1 v.2.2 else .spot v.2.1 v.2.2

def places (W : List (Bool × Bool × Space)) (R : ℕ) :=
  W.map fun d => (d.1,d.2.1,corner R d.2.2)

theorem read_places (W : List (Bool × Bool × Space)) :
    read i j ν (W.map piece) R = Chain.mean i j ν R ((places W R).map mark) := by
  simp only [read,places,List.map_map]
  congr 1
  refine List.map_congr_left fun d _ => ?_
  cases d with | mk b s => cases b <;> rfl

theorem factor_places (W : List (Bool × Bool × Space)) (R : ℕ) :
    factor (places W R) = (W.map fun d => if d.1 then 1 else √2).prod := by
  rw [factor,places,List.map_map]
  rfl

theorem skew_unit (hg : ∑ a ∈ Finset.univ.erase i, g a ^ 2 = 1) : skew i g g = 0 :=
  (div_eq_zero_iff.mp (ratio_self hg)).resolve_right two_ne_zero

theorem skew_opposite (hg : ∑ a ∈ Finset.univ.erase i, g a ^ 2 = 1) : skew i (-g) g = 2 := by
  have := ratio_left i g g
  rw [ratio_self hg,sub_zero,ratio] at this
  linarith

theorem Context.defect_planar (H : Context i j β ν) (hg : ∑ a ∈ Finset.univ.erase i, g a ^ 2 = 1)
    (W : List (Bool × Bool × Space)) (hε : 0 < ε) (hr : 2 * ε ≤ r)
    (hF : Free p r (W.map piece)) (hW : Clear (W.map piece)) (hL : ‖p‖ + r < L) (b s : Bool) :
    Tendsto (fun R => defect i j ν R b (orient g s) g (shell L ε p R) (corner R p)
      ((places W R).map (tint g))) atTop (𝓝 0) := by
  let K := (W.map fun d => if d.1 then 1 else √2).prod
  have hfactor (R) (d : Bool × Bool × Site) :
      factor (d :: places W R) = (if d.1 then 1 else √2) * K := by
    rw [← show factor (places W R) = K from factor_places W R,factor,factor,List.map_cons,List.prod_cons]
  have h1 (R) (u : Bool) : probe i j ν R (orient g s)
      (⟨u,g,corner R p⟩ :: (places W R).map (tint g)) (shell L ε p R) =
      √2 * ((if u then 1 else √2) * K) * read i j ν
        (.well s L ε p :: piece (u,true,p) :: W.map piece) R := by
    have ht := H.probe_tint (R := R) hg s (shell L ε p R) ((u,true,corner R p) :: places W R)
    rw [hfactor] at ht
    simp only [read,List.map_cons,← show (W.map piece).map (Piece.atom R) = (places W R).map mark from by
      simp only [places,List.map_map]
      refine List.map_congr_left fun d _ => ?_
      cases d with | mk b s => cases b <;> rfl] at ht ⊢
    cases u <;> exact ht
  have h2 (R) : mean i j ν R ((places W R).map (tint g)) = K * read i j ν (W.map piece) R := by
    rw [H.mean_tint hg,factor_places,read_places]
  have h3 (R) : mean i j ν R (leg g (corner R p) :: (places W R).map (tint g)) =
      √2 * K * read i j ν (.spot true p :: W.map piece) R := by
    have ht := H.mean_tint (R := R) hg ((false,true,corner R p)::places W R)
    rw [hfactor] at ht
    have he := read_places (i := i) (j := j) (ν := ν) (R := R) ((false,true,p)::W)
    rw [List.map_cons] at he
    change _ = √2 * K * read i j ν (piece (false,true,p) :: W.map piece) R
    rw [he]
    exact ht
  have h4 (s : Bool) : skew i (orient g s) g = if s = false then 2 else 0 := by
    cases s <;> simp [orient,skew_unit hg,skew_opposite hg]
  simp only [defect,h1,multiplier,h4]
  cases b
  · have ht := ((H.free.constant H.state H.ne).single _ _ _ _ s true L hε hr hF hW hL).const_mul (2*K)
    rw [mul_zero] at ht
    refine ht.congr fun R => ?_
    simp only [Bool.not_true,Bool.false_eq_true,ite_false,relic,List.nil_append,h2,
      show piece (false,true,p) = Piece.spot true p from rfl]
    split_ifs <;> ring_nf <;> norm_num
  · cases s
    · have ht := (residue_rule H.state H.ne H.free hε hr hF hW
        (by linarith : ‖p‖ + 2 * ε < L) false).const_mul (√2 * K)
      rw [mul_zero] at ht
      refine ht.congr fun R => ?_
      simp only [Bool.not_false,ite_true,relic,List.cons_append,List.nil_append,h3,
        show piece (true,true,p) = Piece.pole true p from rfl]
      ring
    · have ht := (H.free.exclude H.state H.ne _ _ _ _ true L hε hr hF hW hL).const_mul (√2 * K)
      rw [mul_zero] at ht
      refine ht.congr fun R => ?_
      simp [piece]


end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Mixed
end
