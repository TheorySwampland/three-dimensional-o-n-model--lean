module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Metric
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Roster

/-! A single sequence of angular labels suffices for countably
many magnetic tests. The index filter need not be countably based. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch

open Filter MeasureTheory Critical Uniqueness
open NonGaussian (betaChi)
open scoped Topology Classical

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
  {u : ℕ → ℕ} {Q : FieldLaw 2} {ι Γ I : Type*} [Countable Γ] [MeasurableSpace Γ]
  [MeasurableSingletonClass Γ] {l : Filter ι} {j : ι → ℕ} {t : ℝ} {B D : ι → Set Site}
  {h : Realizes ν S p u Q} {g : I → Annulus t} {b : (I → ℝ) → Γ} {L : ι → Spin → Γ}

theorem Access.list (ha : Access h l j B g b) (hb : Measurable b)
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hj : Tendsto j l atTop)
    (a : ℕ → Γ) (G : ℕ → Decision I) (r : Finset ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in l, ∃ L : Spin → Γ, Measurable L ∧ DependsOn L (B i) ∧
      ∀ m ∈ r, loss vacuum ({σ | L σ = a m}.indicator 1) (((G m).pull g).lattice h (j i)) <
        chargeCost (record g Q) b (a m) (G m) + ε := by
  obtain ⟨F,hF,hu⟩ := ha.roster hb hν hS hj (r.image a) (half_pos hε)
  let X := fun k i => ((F k).pull g).lattice h (j i)
  let Z := fun m i => ((G m).pull g).lattice h (j i)
  have ht : ∀ᶠ i in l, ∀ m ∈ r, loss vacuum (X (a m) i) (Z m i) <
      ε/2 + chargeCost (record g Q) b (a m) (G m) := by
    refine (eventually_all_finite r.finite_toSet).mpr fun m _ => ?_
    refine (record_distance h hν hS hj g (F (a m)) (G m)).eventually_lt_const ?_
    exact (event_triangle _ _ (hb (measurableSet_singleton (a m)))).trans_lt
      (add_lt_add_left (hF (a m)) _)
  filter_upwards [hu,ht] with i hi hi'
  obtain ⟨L,hl,hB,h₁⟩ := hi
  refine ⟨L,hl,hB,fun m hm => ?_⟩
  have hx : Valid (X (a m) i) := lattice_valid h hS _ _
  have hz : Valid (Z m i) := lattice_valid h hS _ _
  have hv : Valid ({σ | L σ = a m}.indicator 1) := (show Valid (1 : Reading) from
    ⟨measurable_const,fun _ => ⟨zero_le_one,le_rfl⟩⟩).mask (hl (measurableSet_singleton (a m)))
  refine (triangle hv hx hz).trans_lt ?_
  exact (add_lt_add (h₁ _ (Finset.mem_image_of_mem a hm)) (hi' m hm)).trans_eq (by ring)

theorem Access.sample (ha : Access h l j B g b) (hb : Measurable b)
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hj : Tendsto j l atTop)
    (a : ℕ → Γ) (G : ℕ → Decision I) :
    ∃ L : ι → Spin → Γ, (∀ i, Measurable (L i)) ∧ (∀ i, DependsOn (L i) (B i)) ∧
      ∀ m, ∀ ε > (0:ℝ), ∀ᶠ i in l,
        loss vacuum (entry L (a m) i) (((G m).pull g).lattice h (j i)) <
          chargeCost (record g Q) b (a m) (G m) + ε := by
  let δ := fun n : ℕ => (1:ℝ)/(n+1)
  let goal := fun i n (L : Spin → Γ) => ∀ m ∈ Finset.range n,
    loss vacuum ({σ | L σ = a m}.indicator 1) (((G m).pull g).lattice h (j i)) <
      chargeCost (record g Q) b (a m) (G m) + δ n
  let P := fun i n => ∃ L : Spin → Γ, Measurable L ∧ DependsOn L (B i) ∧ goal i n L
  have hp (n : ℕ) : ∀ᶠ i in l, P i n :=
    ha.list hb hν hS hj a G (Finset.range n) (show 0 < δ n by unfold δ; positivity)
  let d := fun i => Nat.findGreatest (P i) (j i)
  have hd : Tendsto d l atTop := by
    refine tendsto_atTop.mpr fun n => ?_
    filter_upwards [hj.eventually_ge_atTop n,hp n] with i h₁ h₂
    exact Nat.le_findGreatest (P := P i) h₁ h₂
  have hu (i) : P i (d i) :=
    Nat.findGreatest_spec (P := P i) (Nat.zero_le _)
      ⟨fun _ => b 0,measurable_const,fun _ _ _ => rfl,by simp [goal]⟩
  unfold P at hu
  choose L hl hd' ht using hu
  refine ⟨L,hl,hd',fun m ε hε => ?_⟩
  have he : Tendsto (fun i => δ (d i)) l (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp hd
  filter_upwards [hd.eventually_gt_atTop m,he.eventually_lt_const hε] with i hi hδ
  exact (ht i m (Finset.mem_range.mpr hi)).trans (add_lt_add_right hδ _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch
