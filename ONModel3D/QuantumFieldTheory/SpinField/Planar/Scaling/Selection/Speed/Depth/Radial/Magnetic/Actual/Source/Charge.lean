module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Actual.Channel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Actual.Prepare
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Tactic.Positivity

/-! An estimate for the low coefficients in the original infinite volume.
It applies to differences between two clipped inputs. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Source

open Filter Finset MeasureTheory Critical Stress Stress.Fixed NonGaussian
open Equator.Rigid (normalizedLaw axialUnit)
open Selection.Network.Height
open Selection.Network.Height.Window (readings inner outer synth)
open Selection.Network.Eliminate (low sampleMesh sampleMesh_val invert)
open Selection.Network.Eliminate.Wall (Test Outer row row_apply channel)
open Selection.Letter.Packet.Field Selection.Letter.Packet.Field.Plane.Vertex
open Selection.Letter.Packet.Field.Plane (chamber remote)
open Uniqueness.Rank.Radial.Wall.Read (space)
open ContinuousLinearMap (adjoint)
open Chain.Scale.Report.Gain.Carrier.Spin
open scoped Topology RealInnerProductSpace Ring

local notation "Ω" => SpinConfiguration 2

/-- Continuity of the two operations of removal in true volume, without
the decay gain of the free cube norm. -/
structure Charge {E : Type*} [NormedAddCommGroup E] (ν : ProbabilityMeasure Ω) (i : ℕ) (B : ℝ)
    (U : E → Ω → ℝ) (P : (Ω → ℝ) → E) : Prop where
  low : ∀ a b σ, |U a σ-U b σ| ≤ B*‖a-b‖
  coef : ∀ {X Y}, IsBoundedObservable X → DependsOn X (box i : Set Site) →
    IsBoundedObservable Y → DependsOn Y (box i : Set Site) →
    ‖P X-P Y‖ ≤ B*∫ σ, |X σ-Y σ| ∂ν.toMeasure

variable {ν : ProbabilityMeasure Ω} {Q : FieldLaw 2} {Δ p : ℝ} {S : LatticeFamily} {R c : Spacing}
    {I : Type} [Fintype I] (e : OrthonormalBasis I ℝ (low Q Δ p)) {i : ℕ}

private theorem row_bound {G : I → Outer} {b : I → ℝ} (hG : ∀ j σ, |(G j).val σ| ≤ b j)
    (Z : Test i) :
    ‖row e ν i G Z‖ ≤ (∑ j, |b j|)*(∫ σ, |Z.val σ| ∂ν.toMeasure) := by
  rw [row_apply,sum_mul]
  refine (norm_sum_le _ _).trans (sum_le_sum fun j _ => ?_)
  rw [norm_smul,e.orthonormal.1,mul_one,Real.norm_eq_abs]
  refine abs_integral_le_integral_abs.trans ?_
  rw [← integral_const_mul]
  refine integral_mono (((G j).property.mul Z.property.1).integrable ν).abs
    ((Z.property.1.integrable ν).abs.const_mul _) fun σ => ?_
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right ((hG j σ).trans (le_abs_self _)) (abs_nonneg _)

variable [FiniteDimensional ℝ (low Q Δ p)]

private theorem coefficient_bound {F : I → Test i} {G : I → Outer} {b : I → ℝ}
    (hG : ∀ j σ, |(G j).val σ| ≤ b j) {A B : ℝ} (hA : ‖(channel e ν F G)⁻¹ʳ‖ ≤ A)
    (hB : A*(∑ j, |b j|) ≤ B) {X Y : Ω → ℝ} (hX : IsBoundedObservable X)
    (hx : DependsOn X (box i : Set Site)) (hY : IsBoundedObservable Y)
    (hy : DependsOn Y (box i : Set Site)) :
    ‖(fun j => ⟪e j,coefficient e ν F G X⟫)-(fun j => ⟪e j,coefficient e ν F G Y⟫)‖ ≤
      B*∫ σ, |X σ-Y σ| ∂ν.toMeasure := by
  let Z : Test i := (⟨X,hX,hx⟩ : Test i)-⟨Y,hY,hy⟩
  have hA₀ := (norm_nonneg (channel e ν F G)⁻¹ʳ).trans hA
  have hZ : ‖(channel e ν F G)⁻¹ʳ (row e ν i G Z)‖ ≤ B*∫ σ, |X σ-Y σ| ∂ν.toMeasure := by
    refine ((channel e ν F G)⁻¹ʳ.le_of_opNorm_le hA _).trans ?_
    refine (mul_le_mul_of_nonneg_left (row_bound e hG Z) hA₀).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hB (integral_nonneg fun _ => abs_nonneg _)
  refine le_trans ?_ hZ
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun j => ?_
  rw [Pi.sub_apply,← inner_sub_right,Real.norm_eq_abs]
  unfold Chain.Scale.Report.Gain.Carrier.Spin.coefficient
  rw [dite_eq_left ⟨hX,hx⟩,dite_eq_left ⟨hY,hy⟩,← map_sub,← map_sub]
  exact (abs_real_inner_le_norm _ _).trans_eq (by rw [e.orthonormal.1,one_mul])

variable (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (R : Spacing)

/-- For a bounded family of channel inverses the charge is uniform. -/
theorem charge (F : I → readings (chamber 0 c)) (Y : I → readings (remote 0 unit)) (A : ℝ) :
    ∃ B > (0:ℝ), ∀ i, ‖(channel e ν
      (fun j => Window.inside hS (axialUnit hν) (sampleMesh R i) i (F j))
      (fun j => Window.outside hS (axialUnit hν) (sampleMesh R i) (Y j)))⁻¹ʳ‖ ≤ A →
      Charge ν i B (rawAt hν hS R e F i) (coefAt hν hS R e F Y i) := by
  choose b hb using fun j => (Y j).property.2.1
  obtain ⟨C,hC,hbound⟩ := rawAt_bound hν hS R e F
  refine ⟨max C (A*(∑ j, |b j|)),lt_max_of_lt_left hC,fun i hA =>
    ⟨fun a d σ => ?_,fun hX hx hY hy =>
      coefficient_bound e (b := b) (fun j σ => hb j _) hA (le_max_right _ _) hX hx hY hy⟩⟩
  have he := hbound i (a-d) σ
  rw [sub_eq_add_neg,← neg_one_smul ℝ d,rawAt_add,rawAt_smul] at he
  simp only [neg_one_mul,neg_smul,one_smul,← sub_eq_add_neg] at he
  exact he.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))

private theorem inverse_norm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {A : ℕ → E →L[ℝ] E} {T : E →L[ℝ] E}
    (hu : IsUnit T) (hA : Tendsto A atTop (𝓝 T)) :
    ∀ᶠ n in atTop, ‖(A n)⁻¹ʳ‖ ≤ ‖T⁻¹ʳ‖+1 := by
  let : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  have ht := NormedRing.inverse_continuousAt (R := E →L[ℝ] E) hu.unit
  rw [hu.unit_spec] at ht
  have hc : Tendsto (fun n => ‖(A n)⁻¹ʳ‖) atTop (𝓝 ‖T⁻¹ʳ‖) := (ht.tendsto.comp hA).norm
  exact (hc.eventually (gt_mem_nhds (lt_add_one _))).mono fun _ h => le_of_lt h

/-- One constant works along every sequence approaching the reference law. -/
theorem charge_limit (s : Radial.System Q Δ) (hc : c.val ≤ R.val) (hc₁ : c.val ≤ 1)
    (F : I → readings (chamber 0 c)) (Y : I → readings (remote 0 unit))
    (hclose : ‖(adjoint (synth e (outer s ∘ Y))).comp (synth e (inner s hc₁ ∘ F))-1‖ ≤ 1/4) :
    ∃ B > (0:ℝ), ∀ i : ℕ → ℕ, Tendsto i atTop atTop →
      Tendsto (fun n => law ν S (axialUnit hν) (sampleMesh R (i n))) atTop (𝓝 (normalizedLaw Q)) →
      ∀ᶠ n in atTop, Charge ν (i n) B (rawAt hν hS R e F (i n)) (coefAt hν hS R e F Y (i n)) := by
  let T := (adjoint (synth e (outer s ∘ Y))).comp (synth e (inner s hc₁ ∘ F))
  have hu : IsUnit T := (invert (hclose.trans (by norm_num))).1
  obtain ⟨B,hB,h⟩ := charge e hν hS R F Y (‖T⁻¹ʳ‖+1)
  refine ⟨B,hB,fun i hi hl => ?_⟩
  have hr : ∀ᶠ n in atTop, c.val ≤ (sampleMesh R (i n)).val*i n := by
    filter_upwards [hi.eventually_gt_atTop 0] with n hn
    rwa [sampleMesh_val R hn,div_mul_cancel₀ _ (Nat.cast_pos.mpr hn).ne']
  have hC := Window.channel_limit hS (axialUnit hν) e s hl hr hc₁ F Y
  exact (inverse_norm hu hC).mono fun n hn => h (i n) hn

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Source
end
