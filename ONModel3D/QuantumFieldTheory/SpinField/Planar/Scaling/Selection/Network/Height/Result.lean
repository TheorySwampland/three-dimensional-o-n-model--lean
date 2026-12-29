module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Height.Hidden
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Height.Visit

/-! Elimination of a magnetic band from an arbitrary local reading on
the lattice. Near a cluster law, one ratio B, one neighbourhood and one
late threshold serve all bounded inputs. The templates are bounded
continuous readings, so no point words and no surjectivity of the
magnetic embedding are used. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Height

open Critical NonGaussian MeasureTheory Filter Stress.Fixed
open Recovery.Layer.Match.Sphere (unit)
open Equator.Rigid (axialUnit axialUnit_limit normalizedLaw Growth)
open Eliminate (low sampleMesh vanishing sampleMesh_val)
open Eliminate.Origin (Middle)
open Letter.Packet.Field.Radial (System)
open Letter.Packet.Field.Plane (chamber remote)
open Uniqueness.Rank.Radial.Wall.Read (space)
open Window (readings inner outer inside outside synth)
open ContinuousLinearMap (adjoint)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
    {Q : FieldLaw 2} {R : Spacing} {Δ C D q b : ℝ} {κ : Type} [Fintype κ]
    [FiniteDimensional ℝ (low Q Δ q)] (e : OrthonormalBasis κ ℝ (low Q Δ q))

/-- Half of the radius of the inscribed ball of the reference cube. -/
def half (R : Spacing) : Spacing := ⟨R.val/2,half_pos R.property⟩

/-- For fixed inner readings the ratio is chosen first. After that any
outer readings may be used whose rows are close to the dual basis. -/
theorem effective (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (hQ : Q ∈ clusterLaws ν S p) (s : System Q Δ) (hR : R.val < 1/4096)
    (hC : 0 ≤ C) (hD : 0 ≤ D) (hq : 0 ≤ q) (hb : b < q) (hm : Middle ν S p Q R C)
    (hh : Hidden hν S p Q R (2/R.val) q D)
    {c : Spacing} (hc : c.val ≤ R.val) (hc' : c.val ≤ 1) (X : κ → readings (chamber 0 c)) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ B : ℕ in atTop, ∀ Y : κ → readings (remote 0 unit),
      let f := synth e (inner s hc' ∘ X)
      let g := adjoint (synth e (outer s ∘ Y))
      ‖g.comp f - 1‖ ≤ 1/4 → ‖g‖ ≤ 2 →
      (B:ℝ)^q * ‖g - (low Q Δ q).orthogonalProjectionOnto‖ ≤ 1 →
      ∃ U ∈ 𝓝 Q, ∀ᶠ i in atTop, law ν S (probeUnit ν S p) (sampleMesh R i) ∈ U →
        Effective e ν A C b B i
          (fun j => inside hS (axialUnit hν) (sampleMesh R i) i (X j))
          (fun j => outside hS (axialUnit hν) (sampleMesh R i) (Y j)) := by
  obtain ⟨A,hA,hprice⟩ := Window.price hS (axialUnit hν) X
  refine ⟨A,hA,?_⟩
  have hK : 0 < 2/R.val := div_pos two_pos R.property
  filter_upwards [visit e s hν hS hp (vanishing R) hK hq hb hC hD hA
    (fun i j => inside hS (axialUnit hν) (sampleMesh R i) i (X j))
    (fun r hr _ => (hr.eventually_gt_atTop 0).mono fun n hn => hprice _ _ hn)]
    with B hB Y f g hT hg hd
  refine hB (fun i j => outside hS (axialUnit hν) (sampleMesh R i) (Y j)) _ _ hT hg hd
    fun r hr hl => ⟨?_,relay hν hS hp hQ s hR hC hm hh e Y hr hl⟩
  obtain ⟨_,hu⟩ := Growth.of_twist hν Current.bounded_twist
  have hv := (axialUnit_limit hν hS hp ((vanishing R).comp hr) hl (hu.unit hν hS hp hQ)).1
  refine Window.channel_limit hS (axialUnit hν) e s hv ?_ hc' X Y
  filter_upwards [hr.eventually_gt_atTop 0] with n hn
  rw [sampleMesh_val R hn,div_mul_cancel₀ _ (Nat.cast_pos.mpr hn).ne']
  exact hc

/-- The complete elimination. The inner table projects to the basis of
the band and does not depend on B. -/
theorem physical (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (hQ : Q ∈ clusterLaws ν S p) (s : System Q Δ) (hR : R.val < 1/4096)
    (hC : 0 ≤ C) (hD : 0 ≤ D) (hq : 0 ≤ q) (hb : b < q) (hm : Middle ν S p Q R C)
    (hh : Hidden hν S p Q R (2/R.val) q D) :
    ∃ (hc : (half R).val ≤ 1) (X : κ → readings (chamber 0 (half R))) (A : ℝ), 0 ≤ A ∧
      (low Q Δ q).orthogonalProjectionOnto.comp (synth e (inner s hc ∘ X)) = 1 ∧
      ‖synth e (inner s hc ∘ X)‖ ≤ 2 ∧
      ∀ᶠ B : ℕ in atTop, ∃ Y : κ → readings (remote 0 unit),
        let f := synth e (inner s hc ∘ X)
        let g := adjoint (synth e (outer s ∘ Y))
        ‖g.comp f - 1‖ ≤ 1/4 ∧ ‖g‖ ≤ 2 ∧
        (B:ℝ)^q * ‖g - (low Q Δ q).orthogonalProjectionOnto‖ ≤ 1 ∧
        ∃ U ∈ 𝓝 Q, ∀ᶠ i in atTop, law ν S (probeUnit ν S p) (sampleMesh R i) ∈ U →
          Effective e ν A C b B i
            (fun j => inside hS (axialUnit hν) (sampleMesh R i) i (X j))
            (fun j => outside hS (axialUnit hν) (sampleMesh R i) (Y j)) := by
  have hR₀ : 0 < R.val := R.property
  have hc : (half R).val ≤ R.val := half_le_self hR₀.le
  have hc' : (half R).val ≤ 1 := hc.trans (hR.le.trans (by norm_num))
  obtain ⟨X,hX,hf,hY⟩ := Window.prepare e s hc'
  obtain ⟨A,hA,he⟩ := effective e hν hS hp hQ s hR hC hD hq hb hm hh hc hc' X
  refine ⟨hc',X,A,hA,hX,hf,?_⟩
  filter_upwards [he,eventually_gt_atTop 0] with B hB hB'
  have h₀ : 0 < (B:ℝ)^q := Real.rpow_pos_of_pos (Nat.cast_pos.mpr hB') q
  obtain ⟨Y,hd,hg,hT⟩ := hY (min (((B:ℝ)^q)⁻¹) (1/8)) (by positivity) (min_le_right _ _)
  have hd' : (B:ℝ)^q * ‖adjoint (synth e (outer s ∘ Y)) -
      (low Q Δ q).orthogonalProjectionOnto‖ ≤ 1 :=
    (mul_le_mul_of_nonneg_left (hd.trans (min_le_left _ _)) h₀.le).trans_eq
      (mul_inv_cancel₀ h₀.ne')
  exact ⟨Y,hT,hg,hd',hB Y hT hg hd'⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Height
end
