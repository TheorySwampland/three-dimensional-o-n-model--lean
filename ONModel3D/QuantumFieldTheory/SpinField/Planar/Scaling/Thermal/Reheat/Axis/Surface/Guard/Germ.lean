module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Reconstruction.Quartet
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Block.Exterior
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Boundary
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Opening.Guard.Germ.Pair
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Opening.Guard.Germ
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Opening.Guard.Germ.Limit
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Separation.Boundary.Reverse
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Strong.Extension.Contraction
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The magnetic field near a segment. Restore the row normalization in
the reflected forms before applying the line argument. This leaves both
the exterior estimate and the boundary reading on the given law. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Guard

open MeasureTheory Filter QFTInfra.Foundation Metric
open Critical NonGaussian Scaling
open Critical.Reconstruction (Mirror Region ReflectedSpace)
open Critical.Rotation (JointMirrors)
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Opening.Guard (radii_antitone germ_mean)
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Opening.Guard.Germ (Setting side_open side_null)
open Recovery.Strong.Magnetic (info info_le info_mono)
open QFTInfra.WightmanAxiom (JointDistribution)
open scoped Topology

variable {R : Mirror} {D : Region} {M : MomentFamily 2}

private theorem scaled_space (h : ReflectedSpace M R D) (c : ℝ) :
    ReflectedSpace (fun n l => (c:ℂ)^n • M n l) R D := by
  refine ⟨?_,h.involutive,?_,?_⟩
  · intro k n l f hf t ht
    have hs (i : Fin k) : tsupport ⇑((c:ℂ) ^ n i • f i) ⊆ D (n i) :=
      (tsupport_smul_subset_right (fun _ => (c:ℂ) ^ n i) ⇑(f i)).trans (hf i)
    have hp := h.positive k n l (fun i => (c:ℂ) ^ n i • f i) hs
      (fun i j => (c:ℂ) ^ (n i + n j) • t i j) (by
        intro i j x
        simp only [smul_apply, smul_eq_mul, ht i j x, map_mul, map_pow, Complex.conj_ofReal, pow_add]
        exact mul_mul_mul_comm _ _ _ _)
    simpa only [map_smul,smul_apply] using hp
  · intro n l v f g he
    simp only [smul_apply,h.invariant n l v f g he]
  intro n m l q f g
  obtain ⟨C,hC⟩ := h.bounded n m l q f g
  refine ⟨‖(c:ℂ)^(n+m)‖ * C,fun v => ?_⟩
  rw [smul_apply,norm_smul]
  exact mul_le_mul_of_nonneg_left (hC v) (norm_nonneg _)

theorem scaled_mirrors (h : JointMirrors M) (c : ℝ) :
    JointMirrors (fun n l => (c:ℂ)^n • M n l) :=
  ⟨fun i => scaled_space (h.axis i) c,
    fun i j hij => scaled_space (h.diagonal i j hij) c,
    fun i j hij => scaled_space (h.negativeDiagonal i j hij) c⟩

variable {S : LatticeFamily} {b : ℕ → Length.Band} {a z : ℕ → Spacing} {μ : FieldLaw 2}

theorem exists_setting (hS : IsRawField S) (h : Reheat.Realization S b a z μ) :
    ∃ (M : MomentFamily 2) (W : JointDistribution 2 (Fin 2)), Setting μ M W := by
  obtain ⟨k,r,hk,hr,_,hl⟩ := h.boxRatio hS
  obtain ⟨M,hm,hj⟩ := Reheat.Reconstruction.exists_joint (h.fine.subseq hk) hl
  obtain ⟨W,hW⟩ := Reheat.Reconstruction.realize (h.fine.subseq hk) hl hm hj
  have hx := reconstructs_smul hW ⟨r⁻¹,inv_pos.mpr hr⟩
  have he : (μ.map (fun ω => r • ω)).map (fun ω => r⁻¹ • ω) = μ := by
    rw [map_smul_map_smul,inv_mul_cancel₀ hr.ne']
    simp only [one_smul]
    exact ProbabilityMeasure.toMeasure_injective Measure.map_id
  rw [he] at hx
  obtain ⟨C,hC,hfar,_⟩ := Opening.Block.Exterior.uniform hS h
  exact ⟨_,_,h.regularLaw hS,hx,scaled_mirrors hj.mirrors r⁻¹,⟨C,hC,hfar⟩,
    fun _ hX => Opening.Boundary.cylinder hS h side_open side_null hX⟩

theorem germ (hS : IsRawField S) (h : Reheat.Realization S b a z μ)
    (p q : Point 2) (X : Field 2 → ℝ) (hX : Measurable X) (hx : ∀ ω, X ω ∈ Set.Icc (0:ℝ) 1) :
    Tendsto (fun t : ℝ => ∫ ω, ((μ.toMeasure[X | info (thickening t (segment ℝ p q))]) ω -
      ∫ η, X η ∂μ.toMeasure)^2 ∂μ.toMeasure) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨M,W,hs⟩ := exists_setting hS h
  have hm : IsPositiveMultiple μ μ := by
    refine ⟨⟨1,one_pos⟩,?_⟩
    simp only [one_smul]
    exact ProbabilityMeasure.toMeasure_injective Measure.map_id.symm
  let K := segment ℝ p q
  let m := ∫ η, X η ∂μ.toMeasure
  let φ (h : ℝ) := ∫ ω, ((μ.toMeasure[X | info (thickening h K)]) ω - m) ^ 2 ∂μ.toMeasure
  have hl : MemLp X 2 μ.toMeasure := .of_bound hX.aestronglyMeasurable 1
    (.of_forall fun ω => abs_le.mpr ⟨by linarith only [(hx ω).1], (hx ω).2⟩)
  have hu : Antitone fun n : ℕ => info (thickening (1 / (n + 1 : ℝ)) K) := fun _ _ h =>
    info_mono (thickening_mono (radii_antitone h) K)
  have hsq := Recovery.Separation.Boundary.Reverse.square (ρ := μ.toMeasure) hu
    (fun _ => info_le _) hl
  have hφ : Tendsto (fun n : ℕ => φ (1 / (n + 1 : ℝ))) atTop (𝓝 0) := by
    refine hsq.congr fun n => integral_congr_ae ?_
    filter_upwards [germ_mean (p := p) (q := q) hs hm hX hx] with ω h
    rw [h]
  have hmono {r t : ℝ} (hrt : r ≤ t) : φ r ≤ φ t := by
    have hsub : info (thickening r K) ≤ info (thickening t K) :=
      info_mono (thickening_mono hrt K)
    have h := Recovery.Strong.Extension.contraction (μ := μ.toMeasure)
      (info (thickening r K)) (hl.condExp (m := info (thickening t K)) one_le_two)
      (memLp_const m)
    refine (integral_congr_ae ?_).trans_le h
    filter_upwards [condExp_condExp_of_le (μ := μ.toMeasure) (f := X) hsub (info_le _)] with ω he
    rw [he, condExp_const (info_le _)]
  change Tendsto φ (𝓝[>] 0) (𝓝 0)
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨n, hn⟩ := (hφ.eventually (gt_mem_nhds hε)).exists
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / (n + 1 : ℝ) by positivity)] with r hr
  rw [Real.dist_0_eq_abs, abs_of_nonneg (integral_nonneg fun _ => sq_nonneg _)]
  exact (hmono hr.2.le).trans_lt hn

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Guard
