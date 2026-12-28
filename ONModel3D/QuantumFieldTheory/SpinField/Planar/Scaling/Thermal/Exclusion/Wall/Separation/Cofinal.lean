module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Remote
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior.Compare

/-! It suffices to normalize the source at a cofinal set of exterior
distances. This includes a separate lattice and point-width limit
before taking a dyadic sequence of positions. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Distance

open MeasureTheory Filter Critical Uniqueness
open Delete.Exterior (limits)
open scoped Topology

variable {ι κ I : Type*} {l : Filter ι} {m : Filter κ} {N : ι → ℕ}
  {P : ℝ × κ × ι → Pair} {s b : ℝ} {g : I → ℝ} {w : Filter I}

theorem Uniform.cofinal [w.NeBot] (hu : Uniform l m N P) (hy : Tendsto g w atTop)
    {X : κ × ι → Stress.Fixed.Observable} (hs : 0 < s)
    (hx : ∀ᶠ z in m.curry l, Ball ⌊s * N z.2⌋₊ (X z))
    (ht : Tendsto (fun z : I × κ × ι => ∫ σ, X z.2 σ
      ∂(fieldMeasure (P (g z.1,z.2))).toMeasure) (w.curry (m.curry l)) (𝓝 b)) :
    Tendsto (fun z => ∫ σ, X z.2 σ ∂(fieldMeasure (P z)).toMeasure) (limits l m) (𝓝 b) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => eventually_curry_iff.mpr ?_
  obtain ⟨i,hi,ht'⟩ := ((hy.eventually (hu s hs _ (half_pos hε))).and
    (eventually_curry_iff.mp (Metric.tendsto_nhds.mp ht _ (half_pos hε)))).exists
  filter_upwards [hi] with y hy'
  filter_upwards [hy',ht',hx] with z hz hz' hX
  let f := fun t => ∫ σ, X z σ ∂(fieldMeasure (P (t,z))).toMeasure
  have hm : dist (f y) (f (g i)) ≤ ε/2 := by
    rw [dist_comm,Real.dist_eq]
    exact hz _ hX
  exact (dist_triangle (f y) (f (g i)) b).trans_lt
    ((add_lt_add_of_le_of_lt hm hz').trans_eq (add_halves ε))

theorem integral_one (p : Pair) :
    (∫ _ : SpinConfiguration 2, (1:ℝ) ∂(fieldMeasure p).toMeasure) =
      (Exclusion.Detection.source p).real Set.univ := by
  rw [integral_const,smul_eq_mul,mul_one,← source_fst,map_measureReal_apply measurable_fst
    MeasurableSet.univ, Set.preimage_univ]

theorem Uniform.mass [w.NeBot] (hu : Uniform l m N P) (hy : Tendsto g w atTop)
    (hm : Tendsto (fun z : I × κ × ι =>
      (Exclusion.Detection.source (P (g z.1,z.2))).real Set.univ)
      (w.curry (m.curry l)) (𝓝 1)) :
    Tendsto (fun z => ∫ σ, (P z).source σ ∂vacuum) (limits l m) (𝓝 1) := by
  have hx : ∀ᶠ z in m.curry l, Ball ⌊1 * (N z.2 : ℝ)⌋₊ (fun _ => 1) :=
    .of_forall fun _ => ⟨measurable_const,fun _ _ _ => rfl,fun _ => ⟨zero_le_one,le_rfl⟩⟩
  have ht := hu.cofinal hy (X := fun _ _ => 1) one_pos hx
    (hm.congr fun z => (integral_one (P (g z.1,z.2))).symm)
  exact ht.congr fun z => (integral_one (P z)).trans (Exclusion.Detection.total (P z))

theorem Uniform.dyadic (hu : Uniform l m N P)
    (hm : Tendsto (fun z : ℕ × κ × ι =>
      (Exclusion.Detection.source (P ((2:ℝ)^(z.1+1),z.2))).real Set.univ)
      (atTop.curry (m.curry l)) (𝓝 1)) :
    Tendsto (fun z => ∫ σ, (P z).source σ ∂vacuum) (limits l m) (𝓝 1) :=
  hu.mass (g := fun k : ℕ => (2:ℝ)^(k+1))
    ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<2)).comp
      (tendsto_atTop_mono Nat.le_succ tendsto_id)) hm

section Magnetic

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
  {u : ℕ → ℕ} {Q : FieldLaw 2} {J K : Type} {L : Filter J} {R : Filter K}
  {j : J → ℕ} {f : ℝ × K × J → Pair} {a : K → ℝ} {d A : ℝ}
  {X : K → J → Wall.Observable} {V : ℝ → K → J → Wall.Observable}

open NonGaussian (betaChi)

/-- This interface accepts the dyadic normalization of a positive
pair. The finite-point test may use a different detector at every
distance, and is needed at cofinally many distances only. -/
theorem from_pair (h : Realizes ν S p u Q) (hν : IsFreeBoundaryState betaChi ν)
    (hS : IsRawField S) (hp : p ≠ 0) (hj : Tendsto j L atTop) (hw : Current.BoundedTwist)
    (hx : Delete.Exterior.Near (limits L R) (fun z => u (j z.2.2)) f d)
    (ho : Delete.Exterior.Far (limits L R) (fun z => u (j z.2.2)) f)
    (hX : Exclusion.Detection.Positive.Represents L R a d X f)
    (hV : Delete.Exterior.Represents L R V d f)
    (hu : Delete.Exterior.Compare L R (u ∘ j) V d)
    {C B : ℝ} (hd : Delete.Exterior.Decay L R (u ∘ j) V d C B)
    (hm : Tendsto (fun z : ℕ × K × J =>
      (Exclusion.Detection.source (f ((2:ℝ)^(z.1+1),z.2))).real Set.univ)
      (atTop.curry (R.curry L)) (𝓝 1))
    (hc : ∀ t > (0:ℝ), ∃ᶠ y : ℝ in atTop,
      Clear h (R.curry L) (fun z => j z.2) (fun z => f (y,z)) t)
    (U : Ultrafilter (ℝ × K × J)) (hU : (U : Filter _) ≤ limits L R) :
    Exclusion.Magnetic (U : Filter _) (fun z => j z.2.2) f h := by
  have hn := h.strict.tendsto_atTop.comp hj
  have h' := uniform hn hx hX hV hu
  obtain ⟨_,hb⟩ := hd.sourceBounds hw hn hV hx ho
  exact magnetic h hν hS hp hj hw hb (h'.dyadic hm) h' hc U hU

end Magnetic
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Distance
