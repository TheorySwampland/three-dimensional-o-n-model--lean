module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Plane.Vertex.Double.Record
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Transformation.Vector.Kelvin
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Geometry.Probe

/-! The Hilbert space Kelvin action agrees with substitution
in every measurable function of finitely many punctured tests. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Plane.Vertex

open Critical FirstZero MeasureTheory Stress
open QFTInfra.Foundation (Point)
open QFTInfra.CFT (inversion)
open Equator.Rigid (normalizedLaw)
open Transformation.Vector (lift lift_inversion lift_support project_good project_lift)
open Stress.Multiple.Expansion.Window (Block kelvin kelvin_acts)
open Stress.Shear.Net.Window (raw)
open Current.Lattice.Unique (Within regionSpace raw_mem)
open scoped RealInnerProductSpace

variable {Q : FieldLaw 2} {Δ : ℝ} (s : Radial.System Q Δ)

local notation "ρ" => ProbabilityMeasure.toMeasure (normalizedLaw Q)

theorem kelvin_test_support {f : SpinTest 2}
    (hf : HasCompactSupport ⇑f) (h₀ : 0 ∉ tsupport ⇑f) :
    tsupport ⇑(lift (kelvin Δ) f) ⊆ inversion '' tsupport ⇑f := by
  rw [lift_support]
  refine Set.iUnion_subset fun j y hy => ?_
  obtain ⟨x,hx,rfl⟩ := (kelvin_acts Δ).support (project_good hf h₀ j) hy
  exact ⟨x,tsupport_projectTest_subset (N := 2) j f hx,rfl⟩

include s in
theorem kelvin_joint_law {n : ℕ} (f : Fin n → SpinTest 2)
    (hf : ∀ i, HasCompactSupport ⇑(f i)) (h₀ : ∀ i, 0 ∉ tsupport ⇑(f i)) :
    SameLaw (normalizedLaw Q) f (fun i => lift (kelvin Δ) (f i)) := by
  obtain ⟨g,hg,hw⟩ := (s.normalized n f hf).2 h₀
  have he : (fun i => lift (kelvin Δ) (f i)) = g := by
    funext i
    apply SchwartzMap.ext
    intro x
    obtain ⟨_,h0,hx⟩ := lift_inversion (kelvin_acts Δ) (hf i) (h₀ i)
    by_cases h : x = 0
    · subst x
      exact (image_eq_zero_of_notMem_tsupport h0).trans (hw i).1.symm
    · exact (hx x).trans ((hw i).2 x h).symm
  rw [he]
  exact hg

private theorem lift_test (a : Block) (i : Fin a.n) :
    lift (kelvin Δ) (a.tests i) = (a.invert Δ).tests i := by
  apply SchwartzMap.ext
  intro x
  apply PiLp.ext
  intro j
  change Fin 2 at j
  have h₁ := project_lift (kelvin Δ) (a.tests i) j
  have h₂ := project_component (N := 2) j (a.l i) (a.f i)
  have h₃ := project_component (N := 2) j (a.l i) (kelvin Δ (a.f i))
  have he : kelvin Δ (projectTest (N := 2) j (componentTest (a.l i) (a.f i))) =
      projectTest (N := 2) j (componentTest (a.l i) (kelvin Δ (a.f i))) := by
    calc
      _ = kelvin Δ (if j = a.l i then a.f i else 0) := congrArg (kelvin Δ) h₂
      _ = (if j = a.l i then kelvin Δ (a.f i) else 0) := by split_ifs <;> simp
      _ = _ := h₃.symm
  exact DFunLike.congr_fun (h₁.trans he) x

include s in
private theorem joint_pair {n : ℕ} (f : Fin n → SpinTest 2)
    (hf : ∀ i, HasCompactSupport ⇑(f i)) (h₀ : ∀ i, 0 ∉ tsupport ⇑(f i))
    (g : (Fin n → ℝ) → ℝ) (hg : Measurable g) (a : Block) (ha : a.good) :
    (∫ ω, g (fun i => ω (f i)) * a.value ω ∂ρ) =
      ∫ ω, g (fun i => ω (lift (kelvin Δ) (f i))) * (a.invert Δ).value ω ∂ρ := by
  let d := Fin.append f a.tests
  have hd (i : Fin (n+a.n)) : HasCompactSupport ⇑(d i) :=
    Fin.addCases (fun j => by simpa [d,Fin.append_left] using hf j)
      (fun j => by simpa [d,Fin.append_right] using a.tests_compact ha.compact j) i
  have hD (i : Fin (n+a.n)) : 0 ∉ tsupport ⇑(d i) :=
    Fin.addCases (fun j => by simpa [d,Fin.append_left] using h₀ j)
      (fun j => by simpa [d,Fin.append_right] using a.tests_off ha.off j) i
  let H (u : Fin (n+a.n) → ℝ) := g (fun i => u (i.castAdd a.n)) * ∏ i : Fin a.n, u (i.natAdd n)
  have hH : Measurable H :=
    (hg.comp (Measurable.of_eval fun _ => measurable_pi_apply _)).mul
      (Finset.measurable_prod _ fun _ _ => measurable_pi_apply _)
  have hd₁ : Measurable (fun (ω : Field 2) i => ω (d i)) :=
    Measurable.of_eval fun i => (continuous_eval_const (d i)).measurable
  have hd₂ : Measurable (fun (ω : Field 2) i => ω (lift (kelvin Δ) (d i))) :=
    Measurable.of_eval fun i => (continuous_eval_const _).measurable
  have he := congrArg (fun ν : Measure (Fin (n+a.n) → ℝ) => ∫ u, H u ∂ν)
    (kelvin_joint_law s d hd hD)
  change (∫ u, H u ∂(Measure.map (fun ω i => ω (d i)) ρ)) =
    ∫ u, H u ∂(Measure.map (fun ω i => ω (lift (kelvin Δ) (d i))) ρ) at he
  rw [integral_map hd₁.aemeasurable hH.aestronglyMeasurable,
    integral_map hd₂.aemeasurable hH.aestronglyMeasurable] at he
  simp only [H,d,Fin.append_left,Fin.append_right,lift_test] at he
  exact he

theorem invert_cylinder {n : ℕ} (f : Fin n → SpinTest 2)
    (hf : ∀ i, HasCompactSupport ⇑(f i)) (h₀ : ∀ i, 0 ∉ tsupport ⇑(f i))
    (g : (Fin n → ℝ) → ℝ) (hg : Measurable g) (X Y : Punctured s)
    (hX : ⇑X.val =ᵐ[ρ] fun ω => g (fun i => ω (f i)))
    (hY : ⇑Y.val =ᵐ[ρ] fun ω => g (fun i => ω (lift (kelvin Δ) (f i)))) :
    invertObservation s X = Y := by
  let H := invertObservation s X - Y
  let D : Submodule ℝ (Radial.Ambient Q) := LinearMap.ker (innerSL ℝ H.val).toLinearMap
  have hD : IsClosed (D : Set (Radial.Ambient Q)) :=
    isClosed_eq (continuous_const.inner continuous_id) continuous_const
  have hS : Punctured s ≤ D := by
    refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_) hD
    rintro _ ⟨a,ha,rfl⟩
    let A : Punctured s := ⟨raw s.regular.products a,raw_mem _ ha⟩
    have hg' := within_good ha
    have hP : ⟪Y.val,A.val⟫ = ⟪X.val,(invertObservation s A).val⟫ := by
      rw [invertObservation_word s A hg' rfl]
      change ⟪Y.val,raw s.regular.products a⟫ = ⟪X.val,raw s.regular.products (a.invert Δ)⟫
      simp only [L2.inner_def,Real.inner_apply]
      have hb (b : Block) : ⇑(raw s.regular.products b) =ᵐ[ρ] b.value :=
        Shear.Net.Law.product_ae _ _
      have hp := joint_pair s f hf h₀ g hg (a.invert Δ) (hg'.invert Δ)
      rw [Block.invert_twice hg' Δ] at hp
      calc
        _ = ∫ ω, g (fun i => ω (lift (kelvin Δ) (f i))) * a.value ω ∂ρ :=
          integral_congr_ae (hY.mul (hb a))
        _ = ∫ ω, g (fun i => ω (f i)) * (a.invert Δ).value ω ∂ρ := hp.symm
        _ = _ := (integral_congr_ae (hX.mul (hb (a.invert Δ)))).symm
    change ⟪H.val,A.val⟫ = 0
    change ⟪H,A⟫ = 0
    rw [show H = invertObservation s X - Y from rfl,inner_sub_left,invert_inner_swap]
    exact sub_eq_zero.mpr hP.symm
  have he : ⟪H.val,H.val⟫ = 0 := hS H.property
  exact sub_eq_zero.mp (inner_self_eq_zero.mp (show ⟪H,H⟫ = 0 from he))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Plane.Vertex
end
