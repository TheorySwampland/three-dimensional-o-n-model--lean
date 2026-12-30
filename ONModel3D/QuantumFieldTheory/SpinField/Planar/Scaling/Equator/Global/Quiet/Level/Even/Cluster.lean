module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Group.Word
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Regular
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Compact
import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.SelectionSpace

/-! Retain the neutral group comparison at a cluster law and after an arbitrary common real rescaling. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Even

open Critical NonGaussian Collision Filter
open Collision.Group.Word (Bound)
open FirstZero (RegularLaw)

variable {ν : State} {S : LatticeFamily} {p f g : RealTest} {Q : FieldLaw 2} {c : ℝ}

private theorem cluster_group (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν S p)
    {P N A B : List RealTest} (hP : Windows P) (hN : Windows N)
    (hA : Windows A) (hB : Windows B) (he : A.length = B.length) :
    Bound (moment Q) P N A B := by
  have := OrderedPhase.fieldLaw_t2Space 2
  obtain ⟨a,ha,hl⟩ := hQ
  obtain ⟨k,ρ,hk,ht,_⟩ := probe_extract hν hS hp ha
  have h : ρ = Q := tendsto_nhds_unique ht.1 (hl.comp hk.tendsto_atTop)
  rw [← h]
  exact Bound.of_tendsto (L := atTop)
    (A := fun i => moment (law ν S (probeUnit ν S p) (a (k i))))
    (.of_forall fun _ => law_group hν hS _ _ hP hN hA hB he)
    (fun u v => tendsto_moment ht u v)

/-- Only two labels are needed. They may stand for the same test. -/
def data (Q : FieldLaw 2) (u : Bool → RealTest) : Stable.Data Bool :=
  fun p n => moment Q (p.map u) (n.map u)

theorem stable (hr : RegularLaw Q) {u : Bool → RealTest} (hu : ∀ i, Window (u i)) :
    Stable.Result (data Q u) := by
  let v (i : Bool) : FirstZero.Label := ⟨u i, hu i⟩
  unfold data
  simpa only [FirstZero.table, List.map_map, Function.comp_def, v] using
    hr.stable.pullPair v v

private theorem scaled_data (hr : RegularLaw Q) {u : Bool → RealTest}
    (hu : ∀ i, Window (u i)) (c : ℝ) :
    data (Q.map fun ω => c • ω) u =
      Stable.scaled (data Q u) (fun _ => |c|) (fun _ => |c|) := by
  funext a b
  have he := (stable hr hu).symmetric.neutral a b
  simp only [data,Stable.scaled,List.map_const',List.prod_replicate,moment_map_smul,
    List.length_map] at he ⊢
  by_cases h : a.length = b.length
  · have hs : |c| ^ b.length * |c| ^ b.length = c ^ (b.length+b.length) := by
      rw [← sq,← abs_pow,sq_abs,pow_add,sq]
    rw [h,hs,Complex.ofReal_pow]
  rw [he h,mul_zero,mul_zero]

theorem group (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν S p) {u : Bool → RealTest} (hu : ∀ i, Window (u i))
    (c : ℝ) (a b d e : List Bool) (he : d.length = e.length) :
    Bound (data (Q.map fun ω => c • ω) u) a b d e := by
  have hw (l : List Bool) : Windows (l.map u) := by
    intro q hq
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hq
    exact hu i
  rw [scaled_data (FirstZero.cluster_regular hν hS hp hQ) hu]
  exact (Bound.pull u (cluster_group hν hS hp hQ (hw a) (hw b) (hw d) (hw e)
    (by simpa only [List.length_map] using he))).scale _ (fun _ => abs_nonneg _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Even
end
