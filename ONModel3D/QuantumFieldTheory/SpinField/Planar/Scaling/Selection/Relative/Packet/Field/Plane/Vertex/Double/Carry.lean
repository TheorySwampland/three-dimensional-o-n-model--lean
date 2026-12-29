module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Plane.Vertex.Double.Bin
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Plane.Vertex.Double.Cylinder
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.Tactic.Ring

/-! Carry bounded two-sided observations to the inverted
regions using the same punctured Hilbert space inversion. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Plane.Vertex

open Critical Filter MeasureTheory Stress
open QFTInfra.Foundation (Point)
open QFTInfra.CFT (inversion)
open Equator.Rigid (normalizedLaw)
open Recovery (Cut bits)
open Recovery.Cell (Row)
open Recovery.Block (Generates)
open Recovery.Strong.Magnetic (info info_mono info_le evaluate)
open Transformation.Vector (lift_inversion)
open Stress.Multiple.Expansion.Window (kelvin kelvin_acts)
open scoped Topology RealInnerProductSpace

variable {Q : FieldLaw 2} {Δ : ℝ} (s : Radial.System Q Δ)

local notation "ρ" => ProbabilityMeasure.toMeasure (normalizedLaw Q)
local notation "R" => Collision.Mirror.point 0

private theorem joined_tests {n m : ℕ} {D E : Set (Point 2)}
    (f : Fin n → SpinTest 2) (g : Fin m → SpinTest 2)
    (hf : ∀ i, Recovery.Block.Inside D (f i)) (hg : ∀ i, Recovery.Block.Inside E (g i)) :
    Measurable[info D ⊔ info E] (fun (ω : Field 2) i => ω (Fin.append f g i)) := by
  let _ : MeasurableSpace (Field 2) := info D ⊔ info E
  apply Measurable.of_eval
  intro i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · rw [Fin.append_left]
    exact (evaluate (hf j).1 (hf j).2).mono le_sup_left le_rfl
  · rw [Fin.append_right]
    exact (evaluate (hg j).1 (hg j).2).mono le_sup_right le_rfl

private def puncturedRead {D E : Set (Point 2)} (hD : D ⊆ offPole) (hE : E ⊆ offPole)
    (G : Field 2 → ℝ) (hG : Measurable[info D ⊔ info E] G) (h : ∀ ω, |G ω| ≤ 1) :
    Punctured s := by
  have hm := hG.stronglyMeasurable.aestronglyMeasurable (μ := ρ)
  let H := MemLp.of_bound (p := 2) (hm.mono (sup_le (info_le _) (info_le _))) 1
    (.of_forall fun ω => (Real.norm_eq_abs _).trans_le (h ω))
  exact ⟨H.toLp G,Annulus.region_ae s.regular
    ((hm.mono (sup_le (info_mono hD) (info_mono hE))).congr H.coeFn_toLp.symm)⟩

private theorem puncturedRead_repr {D E : Set (Point 2)} (hD : D ⊆ offPole) (hE : E ⊆ offPole)
    (G : Field 2 → ℝ) (hG : Measurable[info D ⊔ info E] G) (h : ∀ ω, |G ω| ≤ 1) :
    ⇑(puncturedRead s hD hE G hG h).val =ᵐ[ρ] G := by
  unfold puncturedRead
  exact (MemLp.of_bound
    (hG.stronglyMeasurable.aestronglyMeasurable.mono (sup_le (info_le D) (info_le E))) 1
    (.of_forall fun ω => (Real.norm_eq_abs _).trans_le (h ω))).coeFn_toLp

private theorem reflected_pair_carry {D E : Set (Point 2)} {c : ℕ → Cut}
    (hθ : MeasurePreserving zeroMirror ρ ρ) (hc : Generates D (normalizedLaw Q) c)
    (hD : D ⊆ offPole) (hD' : R '' D ⊆ offPole) (hE : E ⊆ offPole) (hE' : R '' E ⊆ offPole)
    (hF : inversion '' D ⊆ E) (hF' : inversion '' (R '' D) ⊆ R '' E)
    (j : ℕ) (M : Row j → Row j → ℝ) (hM : ∀ i k, |M i k| ≤ 1) :
    ∃ W : Punctured s,
      (⇑W.val =ᵐ[ρ] fun ω => M (Recovery.Cell.read c j ω) (Recovery.Cell.read c j (zeroMirror ω))) ∧
      AEStronglyMeasurable[info E ⊔ info (R '' E)] (invertObservation s W).val ρ ∧
      (∀ᵐ ω ∂ρ, |(invertObservation s W).val ω| ≤ 1) := by
  let f (i : Fin j) := (c i.val).test
  let g (i : Fin j) := (mirroredCuts c i.val).test
  let a := Fin.append f g
  let P (u : Fin (j+j) → ℝ) := M
    (fun i => decide (u (i.castAdd j) < (c i.val).level))
    (fun i => decide (u (i.natAdd j) < (c i.val).level))
  have hP : Measurable P := by
    have hbit (i : Fin (j+j)) (b : ℝ) : Measurable (fun (u : Fin (j+j) → ℝ) => decide (u i < b)) := by
      have hset : MeasurableSet {u : Fin (j+j) → ℝ | u i < b} :=
        measurableSet_lt (measurable_pi_apply i) (measurable_const)
      have he : (fun (u : Fin (j+j) → ℝ) => decide (u i < b)) =
          fun u => if u ∈ {v : Fin (j+j) → ℝ | v i < b} then true else false := by
        funext u
        by_cases hu : u i < b <;> simp [hu]
      rw [he]
      exact Measurable.ite hset measurable_const measurable_const
    have hL : Measurable (fun (u : Fin (j+j) → ℝ) (i : Fin j) =>
        decide (u (i.castAdd j) < (c i.val).level)) :=
      Measurable.of_eval fun i => hbit _ _
    have hR : Measurable (fun (u : Fin (j+j) → ℝ) (i : Fin j) =>
        decide (u (i.natAdd j) < (c i.val).level)) :=
      Measurable.of_eval fun i => hbit _ _
    exact (measurable_of_finite (Function.uncurry M)).comp (hL.prodMk hR)
  have hf (i : Fin j) := (hc.1 i.val).1
  have hg (i : Fin j) := ((mirrored_generates hθ hc).1 i.val).1
  have ha (i : Fin (j+j)) : HasCompactSupport ⇑(a i) :=
    Fin.addCases (fun k => by simpa only [a,Fin.append_left] using (hf k).1)
      (fun k => by simpa only [a,Fin.append_right] using (hg k).1) i
  have h₀ (i : Fin (j+j)) : (0 : Point 2) ∉ tsupport ⇑(a i) := by
    have he (y : Point 2) : y ∈ offPole → y ≠ 0 := fun hy => hy
    refine Fin.addCases (fun k => ?_) (fun k => ?_) i
    · simpa only [a,Fin.append_left] using fun hz => he 0 (hD ((hf k).2 hz)) rfl
    · simpa only [a,Fin.append_right] using fun hz => he 0 (hD' ((hg k).2 hz)) rfl
  let G (ω : Field 2) := P (fun i => ω (a i))
  let H (ω : Field 2) := P (fun i => ω (Transformation.Vector.lift (kelvin Δ) (a i)))
  have hG : Measurable[info D ⊔ info (R '' D)] G := hP.comp (joined_tests f g hf hg)
  have hH : Measurable[info E ⊔ info (R '' E)] H := by
    have hh {U V : Set (Point 2)} {b : SpinTest 2}
        (hb : Recovery.Block.Inside U b) (hU : U ⊆ offPole) (hV : inversion '' U ⊆ V) :
        Recovery.Block.Inside V (Transformation.Vector.lift (kelvin Δ) b) := by
      have h0 : 0 ∉ tsupport ⇑b := fun hz => (hU (hb.2 hz)) rfl
      exact ⟨(lift_inversion (kelvin_acts Δ) hb.1 h0).1,
        (kelvin_test_support hb.1 h0).trans ((Set.image_mono hb.2).trans hV)⟩
    have he : (fun i => Transformation.Vector.lift (kelvin Δ) (a i)) =
        Fin.append (fun i => Transformation.Vector.lift (kelvin Δ) (f i)) (fun i => Transformation.Vector.lift (kelvin Δ) (g i)) := by
      funext i
      refine Fin.addCases (fun k => ?_) (fun k => ?_) i
      · simp only [a,Fin.append_left]
      · simp only [a,Fin.append_right]
    have hEq := congrArg (fun b : Fin (j+j) → SpinTest 2 => fun ω : Field 2 => P (fun i => ω (b i))) he
    change H = _ at hEq
    rw [hEq]
    exact hP.comp (joined_tests _ _ (fun i => hh (hf i) hD hF) (fun i => hh (hg i) hD' hF'))
  have hGb (ω) : |G ω| ≤ 1 := hM _ _
  have hHb (ω) : |H ω| ≤ 1 := hM _ _
  let X := puncturedRead s hD hD' G hG hGb
  let Y := puncturedRead s hE hE' H hH hHb
  have hX := puncturedRead_repr s hD hD' G hG hGb
  have hY := puncturedRead_repr s hE hE' H hH hHb
  have he : invertObservation s X = Y := invert_cylinder s a ha h₀ P hP X Y hX hY
  refine ⟨X,hX.trans (.of_forall fun ω => ?_),?_,?_⟩
  · simp only [G,P,a,Fin.append_left,Fin.append_right,f,g]
    have ht := bits_mirrored c ω
    rw [show (fun i : Fin j => decide (ω (mirroredCuts c i.val).test < (c i.val).level)) =
      fun i => decide ((zeroMirror ω) (c i.val).test < (c i.val).level) from
      funext fun i => congrFun ht i.val]
    rfl
  · rw [he]
    exact hH.stronglyMeasurable.aestronglyMeasurable.congr hY.symm
  · rw [he]
    filter_upwards [hY] with ω hω
    rw [hω]
    exact hHb ω

theorem invert_bounded_read {D E : Set (Point 2)} {c : ℕ → Cut}
    (hθ : MeasurePreserving zeroMirror ρ ρ) (hc : Generates D (normalizedLaw Q) c)
    (hD : D ⊆ offPole) (hD' : R '' D ⊆ offPole) (hE : E ⊆ offPole) (hE' : R '' E ⊆ offPole)
    (hF : inversion '' D ⊆ E) (hF' : inversion '' (R '' D) ⊆ R '' E)
    (X : Punctured s) (hX : AEStronglyMeasurable[info D ⊔ info (R '' D)] X.val ρ)
    (hb : ∀ᵐ ω ∂ρ, |X.val ω| ≤ 1) :
    AEStronglyMeasurable[info E ⊔ info (R '' E)] (invertObservation s X).val ρ ∧
      (∀ᵐ ω ∂ρ, |(invertObservation s X).val ω| ≤ 1) := by
  let T : Set (Punctured s) := {W |
    AEStronglyMeasurable[info E ⊔ info (R '' E)] (invertObservation s W).val ρ ∧
      (∀ᵐ ω ∂ρ, |(invertObservation s W).val ω| ≤ 1)}
  have hY : X ∈ closure T := Metric.mem_closure_iff.mpr fun ε hε => by
    obtain ⟨j,M,hM,herr⟩ := approximate_mirrored hθ hc X.val hX hb (sq_pos_of_pos hε)
    obtain ⟨Y,hY,hy₁,hy₂⟩ := reflected_pair_carry s hθ hc hD hD' hE hE' hF hF' j M hM
    refine ⟨Y,⟨hy₁,hy₂⟩,?_⟩
    have hn : ‖X-Y‖^2 = ∫ ω, (X.val ω -
        M (Recovery.Cell.read c j ω) (Recovery.Cell.read c j (zeroMirror ω)))^2 ∂ρ := by
      change ‖X.val-Y.val‖^2 = _
      rw [← real_inner_self_eq_norm_sq,L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub X.val Y.val,hY] with ω h₁ h₂
      rw [Real.inner_apply,h₁,Pi.sub_apply,h₂,pow_two]
    rw [dist_eq_norm]
    exact (sq_lt_sq₀ (norm_nonneg _) hε.le).mp (hn.trans_lt herr)
  obtain ⟨W,hW,ht⟩ := mem_closure_iff_seq_limit.mp hY
  have hW' : Tendsto (fun n => (invertObservation s (W n)).val) atTop
      (𝓝 (invertObservation s X).val) :=
    (continuous_subtypeVal.comp (invertObservation s).continuous).continuousAt.tendsto.comp ht
  have hm : TendstoInMeasure ρ (fun n => ⇑(invertObservation s (W n)).val) atTop
      ⇑(invertObservation s X).val := tendstoInMeasure_of_tendsto_Lp hW'
  obtain ⟨k,_,hlim⟩ := hm.exists_seq_tendsto_ae
  have hclosed := isClosed_aestronglyMeasurable (F := ℝ) (p := 2) (μ := ρ)
    (sup_le (info_le E) (info_le (R '' E)))
  refine ⟨hclosed.mem_of_tendsto hW' (.of_forall fun n => (hW n).1),?_⟩
  have hB := ae_all_iff.mpr fun n : ℕ => (hW (k n)).2
  filter_upwards [hB,hlim] with ω hw ht'
  exact le_of_tendsto ((continuous_abs.tendsto _).comp ht') (.of_forall hw)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Plane.Vertex
end
