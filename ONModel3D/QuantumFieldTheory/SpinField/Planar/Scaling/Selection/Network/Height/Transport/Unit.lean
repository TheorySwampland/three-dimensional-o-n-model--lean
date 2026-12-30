module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Height.Physical

/-! The probe and axial realizations can use the same coupling.
Only the field component changes and the limiting multiplier is fixed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Height.Transport

open Critical Critical.Interaction Collision Filter MeasureTheory NonGaussian QFTInfra.Foundation
open Equator.Rigid (normalizedLaw axialUnit axialUnit_ratio line)
open Uniqueness.Rank.Radial.Wall.Read (gain)
open Recovery.Plane (Realization space)
open Recovery.Plane.Embedding (lattice lattice_apply pull j j_realize physical_apply)
open Recovery.Strong.Mesh (field)
open scoped Topology

variable {Ξ : Type} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {Q : FieldLaw 2}
    {p : RealTest} {a : ℕ → Spacing} {π : ℕ → Ξ → SpinConfiguration 2} {G : Ξ → Field 2}

theorem normalize_field (Q : FieldLaw 2) :
    MeasurePreserving (fun ω => gain Q • ω) Q.toMeasure (normalizedLaw Q).toMeasure :=
  ⟨(continuous_const_smul (gain Q)).measurable,by
    rw [normalizedLaw,ProbabilityMeasure.toMeasure_map]
    rfl⟩

private theorem multiply {f : ℕ → Ξ → ℝ} {g : Ξ → ℝ} {b : ℕ → ℝ} {c : ℝ}
    (hf : ∀ n, Measurable (f n))
    (h : TendstoInMeasure ρ f atTop g) (hb : Tendsto b atTop (𝓝 c)) :
    TendstoInMeasure ρ (fun n ξ => b n * f n ξ) atTop (fun ξ => c * g ξ) := by
  refine (exists_seq_tendstoInMeasure_atTop_iff fun n =>
    ((hf n).const_mul (b n)).aestronglyMeasurable).mpr fun u hu => ?_
  obtain ⟨v,hv,he⟩ := (exists_seq_tendstoInMeasure_atTop_iff fun n =>
    (hf n).aestronglyMeasurable).mp h u hu
  exact ⟨v,hv,he.mono fun ξ hξ => (hb.comp (hu.comp hv).tendsto_atTop).mul hξ⟩

theorem normalize
    (r : Realization ρ ν.toMeasure Q π G (fun i => field S (probeUnit ν S p) (a i)))
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (ha : Vanishing a)
    (hl : Tendsto (fun i => law ν S (probeUnit ν S p) (a i)) atTop (𝓝 Q))
    (hQ : 0 < line Q 1) :
    Realization ρ ν.toMeasure (normalizedLaw Q) π (fun ξ => gain Q • G ξ)
      (fun i => field S (axialUnit hν) (a i)) := by
  refine ⟨r.mesh,(normalize_field Q).comp r.field,
    fun i => (lattice_scaled hS (axialUnit hν) (a i)).1,fun f => ?_⟩
  have h := multiply (fun n => (continuous_eval_const f).measurable.comp
    ((r.measurable n).comp (r.mesh n).measurable)) (r.limit f)
    (axialUnit_ratio hν hS hp ha hl hQ)
  refine h.congr_left fun n => .of_forall fun ξ => ?_
  change (axialUnit hν (a n)).val / (probeUnit ν S p (a n)).val *
      ((probeUnit ν S p (a n)).val * S (a n) (π n ξ) f) =
    (axialUnit hν (a n)).val * S (a n) (π n ξ) f
  rw [← mul_assoc,div_mul_cancel₀ _ (probeUnit ν S p (a n)).property.ne']

open Recovery.Strong.Magnetic (info evaluate)
open Letter.Packet.Field.Plane (zeroRecord)

theorem scalar_record (c : ℝ) :
    @Measurable (Field 2) (Field 2) zeroRecord zeroRecord (fun ω => c • ω) := by
  have hinfo (D : Set (Point 2)) :
      @Measurable (Field 2) (Field 2) (info D) (info D) (fun ω => c • ω) := by
    unfold info
    apply measurable_comap_iff.mpr
    let _ : MeasurableSpace (Field 2) := info D
    refine Measurable.of_eval fun f => ?_
    change Measurable fun w : Field 2 => c * w f.val
    exact (evaluate f.property.1 f.property.2).const_mul c
  intro D hD
  change MeasurableSet[⨅ n, info (Letter.Packet.Field.Plane.Projection.strip
    Letter.Packet.Field.Plane.normal 0 (Letter.Packet.Field.Plane.thickness n))] D at hD
  exact MeasurableSpace.measurableSet_iInf.mpr fun n =>
    hinfo _ (MeasurableSpace.measurableSet_iInf.mp hD n)

theorem recover_field (hQ : 0 < line Q 1) :
    MeasurePreserving (fun ω => (gain Q)⁻¹ • ω) (normalizedLaw Q).toMeasure Q.toMeasure := by
  have h : gain Q ≠ 0 := (inv_pos.mpr (Real.sqrt_pos.mpr hQ)).ne'
  have hm : Measurable (fun ω : Field 2 => (gain Q)⁻¹ • ω) :=
    (continuous_const_smul _).measurable
  refine ⟨hm,?_⟩
  rw [← (normalize_field Q).map_eq,Measure.map_map hm (normalize_field Q).measurable,
    show (fun ω : Field 2 => (gain Q)⁻¹ • ω) ∘ (fun ω => gain Q • ω) = id from
      funext fun ω => inv_smul_smul₀ h ω,Measure.map_id]

omit [IsProbabilityMeasure ρ] in
theorem recover_lattice
    (r : Realization ρ ν.toMeasure Q π G (fun i => field S (probeUnit ν S p) (a i)))
    (hν : IsFreeBoundaryState betaChi ν)
    (b : Realization ρ ν.toMeasure (normalizedLaw Q) π (fun ξ => gain Q • G ξ)
      (fun i => field S (axialUnit hν) (a i)))
    (hQ : 0 < line Q 1) (x : space Q) :
    ∃ y : space (normalizedLaw Q), lattice b y = lattice r x := by
  have hx := mem_lpMeas_iff_aestronglyMeasurable.mp x.property
  have h := recover_field hQ
  let f := fun ω : Field 2 => (gain Q)⁻¹ • ω
  have hy : AEStronglyMeasurable[zeroRecord] (pull h x.val) (normalizedLaw Q).toMeasure :=
    ⟨hx.mk x.val ∘ f,hx.stronglyMeasurable_mk.comp_measurable (scalar_record _),
      (Lp.coeFn_compMeasurePreserving x.val h).trans
        (h.quasiMeasurePreserving.ae_eq_comp hx.ae_eq_mk)⟩
  let y : space (normalizedLaw Q) :=
    ⟨pull h x.val,mem_lpMeas_iff_aestronglyMeasurable.mpr hy⟩
  have he : pull b.field y.val = pull r.field x.val := by
    apply Lp.ext
    refine ((Lp.coeFn_compMeasurePreserving _ b.field).trans
      (b.field.quasiMeasurePreserving.ae_eq_comp (Lp.coeFn_compMeasurePreserving x.val h))).trans ?_
    refine EventuallyEq.trans ?_ (Lp.coeFn_compMeasurePreserving x.val r.field).symm
    have h₀ : gain Q ≠ 0 := (inv_pos.mpr (Real.sqrt_pos.mpr hQ)).ne'
    exact .of_forall fun ξ => congrArg (⇑x.val) (inv_smul_smul₀ h₀ (G ξ))
  refine ⟨y,Subtype.ext (funext fun n => ?_)⟩
  rw [lattice_apply,lattice_apply,he]

open Equator.Loop.Time.Light

theorem range
    (r : Realization ρ ν.toMeasure Q π G (fun i => field S (probeUnit ν S p) (a i)))
    (hν : IsFreeBoundaryState betaChi ν)
    (b : Realization ρ ν.toMeasure (normalizedLaw Q) π (fun ξ => gain Q • G ξ)
      (fun i => field S (axialUnit hν) (a i)))
    (hS : IsRawField S) (hQ : 0 < line Q 1) (ha : Vanishing a)
    (hl : Tendsto (fun i => law ν S (probeUnit ν S p) (a i)) atTop (𝓝 Q))
    (hn : Q.toMeasure ≠ Measure.dirac (0 : Field 2))
    (hl' : Tendsto (fun i => law ν S (axialUnit hν) (a i)) atTop (𝓝 (normalizedLaw Q)))
    (hn' : (normalizedLaw Q).toMeasure ≠ Measure.dirac (0 : Field 2))
    {U : Ultrafilter ℕ} (hu : (U : Filter ℕ) ≤ atTop)
    {V : Ultrafilter Index} (hv : (V : Filter Index) ≤ mesh U)
    {t : ℕ → ℝ} (ht : Tendsto t atTop atTop)
    (he : ∀ i, (a i).val = (Real.exp (t i))⁻¹) :
    Set.range (j r hν hS ha hl hn hu hv ht he) ⊆ Set.range (j b hν hS ha hl' hn' hu hv ht he) := by
  rintro _ ⟨x,rfl⟩
  obtain ⟨y,hy⟩ := recover_lattice r hν b hQ x
  refine ⟨y,?_⟩
  apply (Plane.realize hν hv (ht.mono_left hu)).injective
  rw [j_realize,j_realize,physical_apply,physical_apply,hy]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Height.Transport
end
