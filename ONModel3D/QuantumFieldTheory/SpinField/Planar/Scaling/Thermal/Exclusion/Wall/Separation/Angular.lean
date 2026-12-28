module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Product
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Sample

/-! Select one actual angular charge on the patch for a countable
magnetic label. Its joint weak limit with every finite magnetic test
is the original labelled record. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch

open Filter MeasureTheory Critical Uniqueness
open NonGaussian (betaChi)
open scoped Topology Classical

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
  {u : ℕ → ℕ} {Q : FieldLaw 2} {ι Γ I : Type*} [Countable Γ] [MeasurableSpace Γ]
  [MeasurableSingletonClass Γ] {l : Filter ι} {j : ι → ℕ} {t : ℝ} {B D : ι → Set Site}
  {h : Realizes ν S p u Q} {g : I → Annulus t} {b : (I → ℝ) → Γ} {L : ι → Spin → Γ}

omit [Countable Γ] in
theorem Table.of_cost (hl : ∀ i, Measurable (L i)) (hb : Measurable b)
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hj : Tendsto j l atTop)
    (ha : ∀ k, ∀ ε > (0:ℝ), ∃ F : Decision I, chargeCost (record g Q) b k F < ε ∧
      ∀ᶠ i in l, loss vacuum (entry L k i) ((F.pull g).lattice h (j i)) < ε) :
    Table h l j g L b := by
  refine ⟨hl,hb,fun k G => Metric.tendsto_nhds.mpr fun ε hε => ?_⟩
  have hp : 0 < ε / 3 := by positivity
  obtain ⟨F,hF,h₁⟩ := ha k _ hp
  have he : MeasurableSet {x | b x = k} := hb (measurableSet_singleton k)
  have hx := event_error he (F.first (record g Q)) (G.first _) G.bound
  rw [← event_distance F he] at hx
  have ht := Metric.tendsto_nhds.mp (record_product h hν hS hj g F G) _ hp
  filter_upwards [h₁,ht] with i hi hu
  have hm : MeasurableSet {σ | L i σ = k} := hl i (measurableSet_singleton k)
  have hy := lattice_valid h hS (G.pull g) (j i)
  have hz := event_error hm ((lattice_valid h hS (F.pull g) (j i)).int vacuum)
    (hy.int vacuum) hy.2
  rw [Real.dist_eq] at hu ⊢
  have h₂ := hz.trans_lt hi
  have h₃ := hx.trans_lt hF
  exact abs_lt.mpr (by
    constructor <;> linarith only [(abs_lt.mp h₂).1,(abs_lt.mp h₂).2,
      (abs_lt.mp h₃).1,(abs_lt.mp h₃).2,(abs_lt.mp hu).1,(abs_lt.mp hu).2])

theorem Access.table (ha : Access h l j B g b) (hb : Measurable b)
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hj : Tendsto j l atTop) :
    ∃ L : ι → Spin → Γ, (∀ i, DependsOn (L i) (B i)) ∧ Table h l j g L b := by
  let δ := fun n : ℕ => (1:ℝ)/(n+1)
  have hd (n) : 0 < δ n := by unfold δ; positivity
  let : Nonempty Γ := ⟨b 0⟩
  obtain ⟨a,h₁⟩ := exists_surjective_nat (Γ × ℕ)
  choose G hG using fun n => Decision.event (μ := record g Q)
    (hb (measurableSet_singleton (a n).1)) (hd (a n).2)
  obtain ⟨L,hl,hB,ht⟩ := ha.sample hb hν hS hj (fun n => (a n).1) G
  refine ⟨L,hB,Table.of_cost hl hb hν hS hj (fun k ε hε => ?_)⟩
  have hu : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨m,hm⟩ := (hu.eventually_lt_const (half_pos hε)).exists
  obtain ⟨n,hn⟩ := h₁ (k,m)
  have hc : chargeCost (record g Q) b (a n).1 (G n) < δ (a n).2 := hG n
  have ht' := ht n _ (half_pos hε)
  rw [hn] at hc ht'
  refine ⟨G n,(hc.trans hm).trans (half_lt_self hε),?_⟩
  exact ht'.mono fun i hi => hi.trans_le (by
    exact (add_le_add (hc.trans hm).le le_rfl).trans_eq (add_halves ε))

theorem Access.realize (ha : Access h l j B g b) (hb : Measurable b)
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hj : Tendsto j l atTop)
    (hs : Supported h l j D g) :
    ∃ L : ι → Spin → Γ, (∀ i, DependsOn (L i) (B i)) ∧ Table h l j g L b ∧
      Tight l L ∧ ∀ k, Strong h l j t D (entry L k) := by
  obtain ⟨L,hl,ht⟩ := ha.table hb hν hS hj
  exact ⟨L,hl,ht,ht.tight,ht.strong hν hS hj hs⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch
