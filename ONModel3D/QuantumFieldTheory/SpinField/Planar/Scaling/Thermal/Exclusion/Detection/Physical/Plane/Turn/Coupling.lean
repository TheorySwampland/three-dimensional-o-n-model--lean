module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Reading.Forecast
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Patch
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Restart.Omit.Field
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Outside.Turn.Measure
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Rotated

/-! Turn a sequence of lattice cuts into the fixed plane, keeping
the joint realization and an invertible magnetic coordinate map.
The time coordinate is reversed by this turn. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Turn

open Filter MeasureTheory Critical Uniqueness StatisticalMechanics
open Stiffness.Markov (reindex reindex_symm)
open NonGaussian (betaChi)
open Selection.Network.Eliminate.Origin.Outside (turn turn_preserving)
open Wall (vacuum)
open Wall.Separation (Window)
open Wall.Separation.Patch
open QFTInfra.Foundation Recovery
open Recovery.Plane (Realization Transports)
open Recovery.Strong.Mesh (field)
open Collar (Sample Reads Near Forecast score table)
open scoped Topology BoundedContinuousFunction

local notation "Ω" => SpinConfiguration 2
variable {ν : ProbabilityMeasure Ω} {S : LatticeFamily} {p : RealTest}
    {u : ℕ → ℕ} {Q : FieldLaw 2} {t c : ℝ} {b : ℕ → ℕ}
    {h : Realizes ν S p u Q} {K V : Set (Point 2)}
    {ι Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {π : ℕ → Ξ → Ω} {G : Ξ → Field 2} {U : Ultrafilter ι} {j : ι → ℕ}
    {D : ℕ → Set Site} {R : ι → Set Site} {τ : Field 2 ≃ᵐ Field 2}
    {F : Field 2 →ᵇ ℝ}

open Recovery.Letter.Restart.Symmetry (Space point_linear)
open Selection.Meet.Restart.Tagged.Omit (rotate spatial measurable_rotate)
open Selection.Letter.Packet.Field.Annulus (move moveEquiv)
open Selection.Network.Eliminate.Origin.Rotated

def sample (b : ℕ → ℕ) (π : ℕ → Ξ → Ω) (n : ℕ) := reindex (turn (b n)).symm ∘ π n

def patch (b : ℕ → ℕ) (D : ℕ → Set Site) (n : ℕ) := turn (b n) ⁻¹' D n

def axis : Space := ⟨Equiv.swap 0 2,fun i => decide (i = 0)⟩

def rotateEquiv (g : Space) : Field 2 ≃ᵐ Field 2 :=
  let A : SpinTest 2 →L[ℝ] SpinTest 2 := SchwartzMap.compCLMOfContinuousLinearEquiv ℝ
    (point_linear g).toContinuousLinearEquiv
  ⟨⟨rotate g,fun ω => ω.comp A,fun ω => by
    refine ContinuousLinearMap.ext fun f => congrArg ω (SchwartzMap.ext fun x => ?_)
    change f ((point_linear g) ((point_linear g).symm x)) = _
    rw [LinearIsometryEquiv.apply_symm_apply],
   fun ω => by
    refine ContinuousLinearMap.ext fun f => congrArg ω (SchwartzMap.ext fun x => ?_)
    change f ((point_linear g).symm ((point_linear g) x)) = _
    rw [LinearIsometryEquiv.symm_apply_apply]⟩,
   measurable_rotate g,(A.precomp ℝ).continuous.measurable⟩

def coordinates (t : ℝ) : Field 2 ≃ᵐ Field 2 :=
  (moveEquiv (Pi.single 2 t)).trans (rotateEquiv axis)

omit [MeasurableSpace Ξ] in
theorem inverse (b : ℕ → ℕ) (π : ℕ → Ξ → Ω) (n : ℕ) (ξ : Ξ) :
    reindex (turn (b n)) (sample b π n ξ) = π n ξ :=
  reindex_symm (turn (b n)).symm _

theorem coupling (r : Sample h ρ π G)
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hb : Tendsto (fun n => (Window.mesh h n).val * (b n : ℝ)) atTop (𝓝 c)) :
    MeasurePreserving (coordinates c) Q.toMeasure Q.toMeasure ∧
      Sample h ρ (sample b π) (coordinates c ∘ G) := by
  let e (i : ℕ) : Site := Pi.single 2 (b i : ℤ)
  let v : Point 2 := Pi.single 2 c
  have ha : Vanishing (Window.mesh h) := vanishing_reciprocal h.strict h.pos
  have hv : Tendsto (fun i => location (Window.mesh h i) (e i)) atTop (𝓝 v) := by
    refine tendsto_pi_nhds.mpr fun i => ?_
    by_cases hi : i = 2
    · subst i
      simpa only [location,e,v,Pi.single_eq_same,Int.cast_natCast] using hb
    simp [location,e,v,hi]
  have hs := Recovery.Plane.Embedding.shifted r hν hS ha h.limit.1 hv
  have ht : MeasurePreserving (coordinates c) Q.toMeasure Q.toMeasure :=
    (rotate_preserving hν hS h.limit.1).comp (Recovery.Plane.stationary hν hS ha h.limit.1 v)
  refine ⟨ht,fun n => (inverse_turn_preserving hν (b n)).comp (r.mesh n),
    ht.comp r.field,r.measurable,fun f => ?_⟩
  change TendstoInMeasure ρ (fun i ξ => field S (probeUnit ν S p) (Window.mesh h i)
    (reindex (turn (b i)).symm (π i ξ)) f) atTop
    (fun ξ => rotate axis (move v (G ξ)) f)
  simp only [reindex_turn,mesh_rotate hS]
  exact hs.limit (spatial axis f)

variable {J : Set.Iic (instMeasurableSpaceField 2)}

theorem recentered (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : Realizes ν S p u Q) (b : ℕ → ℕ) (D : ℕ → Set Site)
    (hf : ∀ ω, F ω ∈ Set.Icc (0:ℝ) 1) (n : ℕ) :
    ν.toMeasure[score h F n ∘ reindex (turn (b n)) | Cell.information (D n)] =ᵐ[ν.toMeasure]
      predictOld (patch b D n) (score h F n) ∘ reindex (turn (b n)) := by
  have he : ν.toMeasure = vacuum := congrArg ProbabilityMeasure.toMeasure
    (free_unique hν NonGaussian.Threshold.free_at_chi)
  have hz : ν.toMeasure[score h F n | CenterPlane.observed 2 (patch b D n)] =ᵐ[ν.toMeasure]
      predictOld (patch b D n) (score h F n) := by
    rw [he]
    exact predictOld_eq _ (Collar.valid h hS hf n)
  have hv := turn_preserving hν (b n)
  rw [Cell.information_eq]
  exact (Stiffness.Markov.condExp_reindex (U := patch b D n) (V := D n) (turn (b n)) hv
    (fun _ => Iff.rfl) ((Collar.valid h hS hf _).int _)).trans
      (hv.quasiMeasurePreserving.ae_eq_comp hz)

/-- Transport in the aligned plane supplies the true vacuum prediction
on the moving table, with a magnetic limit on the original coupling. -/
theorem reading (r : Sample h ρ π G)
    (r' : Sample h ρ (sample b π) (τ ∘ G))
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hj : Tendsto j (U : Filter ι) atTop)
    (hd : Transports ρ ν.toMeasure Q (sample b π) (τ ∘ G)
      (fun n => Cell.information (D n)) J.val)
    (hf : ∀ ω, F ω ∈ Set.Icc (0:ℝ) 1) :
    ∃ y, Measurable y ∧ (∀ ω, y ω ∈ Set.Icc (0:ℝ) 1) ∧
      Reads ρ π G U j
        (fun i => predictOld (patch b D (j i)) (score h F (j i))) y := by
  let Z n := score h F n ∘ reindex (turn (b n))
  let H := ⇑F ∘ τ.symm
  have hm : Measurable H := F.continuous.measurable.comp τ.symm.measurable
  have hb (ω) : H ω ∈ Set.Icc (0:ℝ) 1 := hf _
  have hz (n) : MemLp (Z n) 2 ν.toMeasure := Block.Joint.unit_memLp
    ((Collar.valid h hS hf n).1.comp (turn_preserving hν _).measurable) (fun _ => hf _)
  have hh : MemLp H 2 Q.toMeasure := Block.Joint.unit_memLp hm hb
  have hs : Separation.Transfer.Square ρ (fun n => Z n ∘ sample b π n) (H ∘ (τ ∘ G)) := by
    refine ⟨hh.comp_measurePreserving r'.field,fun n => (hz n).comp_measurePreserving
      (r'.mesh n),?_⟩
    have hc := coupled_score h hν hS (fun n => (r.mesh n).measurable)
      (fun n => (r.mesh n).map_eq) r.field.measurable r.field.map_eq r.limit F
    simpa only [Z,H,Function.comp_apply,inverse,MeasurableEquiv.symm_apply_apply,score] using hc
  let Y := Q.toMeasure[H | J.val]
  let V := fun ω => max 0 (min 1 (Y ω))
  have hy : Measurable V :=
    (measurable_const.max (measurable_const.min stronglyMeasurable_condExp.measurable)).mono
      hd.limit le_rfl
  have hk : Y =ᵐ[ρ.map (τ ∘ G)] V := by
    rw [r'.field.map_eq]
    filter_upwards [Block.Joint.conditional_mem (ρ := Q.toMeasure) hm hb hd.limit] with ω hw
    exact (show Y ω = max 0 (min 1 (Y ω)) by rw [min_eq_right hw.2,max_eq_right hw.1])
  refine ⟨V ∘ τ,hy.comp τ.measurable,fun _ => ⟨le_max_left ..,
    max_le zero_le_one (min_le_left ..)⟩,?_⟩
  refine ((hd.project hh hz hs).limit.comp hj).congr fun i => integral_congr_ae ?_
  have he := (r'.mesh (j i)).quasiMeasurePreserving.ae (recentered hν hS h b D hf (j i))
  filter_upwards [he,ae_of_ae_map r'.field.measurable.aemeasurable hk] with ξ hx hy'
  change ((ν.toMeasure[Z (j i) | Cell.information (D (j i))]) (sample b π (j i) ξ) -
    Y ((τ ∘ G) ξ)) ^ 2 = _
  change (ν.toMeasure[Z (j i) | Cell.information (D (j i))]) (sample b π (j i) ξ) =
    predictOld (patch b D (j i)) (score h F (j i))
      (reindex (turn (b (j i))) (sample b π (j i) ξ)) at hx
  rw [hx,inverse,hy']
  rfl

theorem forecast (r : Sample h ρ π G)
    (r' : Sample h ρ (sample b π) (τ ∘ G))
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hQ : Q.toMeasure ≠ Measure.dirac (0 : Field 2)) (hj : Tendsto j (U : Filter ι) atTop)
    (hd : Transports ρ ν.toMeasure Q (sample b π) (τ ∘ G)
      (fun n => Cell.information (D n)) J.val)
    (hk : Near h U j K (patch b D ∘ j)) (hK : IsCompact K)
    (ho : IsOpen V) (hv : K ⊆ V) (ha : ∀ x ∈ V, t/2 ≤ ‖x‖ ∧ ‖x‖ ≤ 2*t)
    (hr : ∀ᶠ i in (U : Filter ι), table h V (j i) ⊆ R i) :
    Forecast h U j t (patch b D ∘ j) R :=
  hk.forecast hK hν hS hQ hj ho hv ha hr r (fun _ hf => reading r r' hν hS hj hd hf)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Turn
end
