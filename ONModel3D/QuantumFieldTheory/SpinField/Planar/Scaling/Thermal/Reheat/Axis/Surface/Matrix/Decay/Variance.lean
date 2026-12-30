module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Matrix.Fitted.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Contact.Split.Correlation
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Contact.Split.Correlation

/-! A common unitary has small vacuum variance when the two localized
windows have small covariance across their sampled patches. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Decay

open Filter Matrix UniqueCFT.Entropy
open Equator.Loop.Time
open Light Light.Ultra Light.Recover
open Light.Lift (expect)
open Lower.Splitting (variance contractive_action)
open scoped Topology Kronecker InnerProductSpace Matrix.Norms.L2Operator

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Ω : H} {A B : VonNeumannAlgebra H} {a : H →L[ℂ] H}

def CovBound (b : ℕ → Length.Band) (l : Filter Index) (P Q : Light.Patch) (ε : ℝ) : Prop :=
  ∀ᶠ i in l, ∀ (X : Matrix (P.space i) (P.space i) ℂ)
      (Y : Matrix ((P.remove Q).space i) ((P.remove Q).space i) ℂ), ‖X‖ ≤ 1 → ‖Y‖ ≤ 1 →
        ‖expect (Surface.Patch.joint b P Q i) (X ⊗ₖ Y) -
          expect (Mutual.product (Surface.Patch.joint b P Q i)) (X ⊗ₖ Y)‖ ≤ ε

variable {P Q : Light.Patch} {b : ℕ → Length.Band} {V : Ultrafilter Index} {l : Filter ℕ}
  {W : H →ₗᵢ[ℂ] Ultra.Space V Wave.Layer}

theorem variance_le (h : ∀ᶠ i : Index in V, P i.1 i.2.1 ∪ Q i.1 i.2.1 ⊆ Equator.Plane.layer i.2.1)
    (hV : (V : Filter Index) ≤ mesh l) (hv : W Ω = vector V (state b))
    (hA : Localized V W P A) (hB : Localized V W (P.remove Q) B)
    (ha : a ∈ A) (hb : a ∈ B) (hu : a ∈ unitary (H →L[ℂ] H))
    {ε : ℝ} (hc : CovBound b V P Q ε) : ‖variance Ω a‖ ≤ ε := by
  let Z := view (Wave.coords P Q h) W
  let I := P.space
  let J := (P.remove Q).space
  let K := P.extra Q
  let L := westChart V I J K
  let R := eastChart V I J K
  have hn := digits_atTop hV
  have hleft := (hA.west h).transport L (fun i => Wave.rows (A := I i) (J i × K i))
    (.of_forall fun i _ => westChart_rows V I J K i)
  have hright := (hB.east h).transport R (fun i => Wave.rows (A := J i) (I i × K i))
    (.of_forall fun i _ => eastChart_rows V I J K i)
  obtain ⟨X,hX,hx⟩ := contractive_action hn hleft ha hu (Ω := Ω)
  obtain ⟨Y,hY,hy⟩ := contractive_action hn hright hb hu (Ω := Ω)
  have hwest := L.operator_lift (rowSeq (fun i => J i × K i) X hX) (view L Z Ω)
  rw [unitary_view,hx,unitary_view,west_lift] at hwest
  have heast := R.operator_lift (rowSeq (fun i => I i × K i) Y hY) (view R Z Ω)
  rw [unitary_view,hy,unitary_view,east_lift] at heast
  have hZ : Z Ω = vector V (Wave.vacuum (Surface.Patch.array b P Q) (Surface.Patch.array_trace b P Q)) := by
    apply (Wave.coords P Q h).unitary.injective
    rw [unitary_view,hv,Surface.Patch.coords_vacuum]
  let w (i : Index) := (Surface.Patch.array b P Q i).map Complex.ofReal
  have hVac : Wave.Rep V w (Z Ω) := by
    rw [hZ]
    exact Wave.rep_vacuum _ _ _
  have hXrep : Wave.Rep V (fun i => Light.Lift.west (X i) (w i)) (Z (a Ω)) := by
    rw [← hwest]
    exact hVac.west X hX
  have hYrep : Wave.Rep V (fun i => Light.Lift.east (Y i) (w i)) (Z (a Ω)) := by
    rw [← heast]
    exact hVac.east Y hY
  let ρ := Surface.Patch.joint b P Q
  have hJoint : Tendsto (fun i => expect (ρ i) (star (X i) ⊗ₖ Y i)) V (𝓝 ⟪a Ω,a Ω⟫_ℂ) := by
    simpa only [LinearIsometry.inner_map_map] using (hXrep.gram hYrep).congr fun i => by
      symm
      simpa only [star_one,Matrix.mul_one,Matrix.one_mul,Light.Lift.west,Light.Lift.east,one_kronecker_one]
        using Light.Lift.joint_eq (Surface.Patch.joint_eq_array b P Q i) (X i) 1 1 (Y i)
  have hLeft : Tendsto (fun i => expect (traceRight (ρ i)) (star (X i))) V (𝓝 ⟪a Ω,Ω⟫_ℂ) := by
    simpa only [LinearIsometry.inner_map_map] using (hXrep.gram hVac).congr fun i => by
      symm
      rw [Light.Lift.left]
      simpa only [star_one,Matrix.mul_one,Matrix.one_mul,Light.Lift.west,Light.Lift.east,one_kronecker_one]
        using Light.Lift.joint_eq (Surface.Patch.joint_eq_array b P Q i) (X i) 1 1 1
  have hRight : Tendsto (fun i => expect (traceLeft (ρ i)) (Y i)) V (𝓝 ⟪Ω,a Ω⟫_ℂ) := by
    simpa only [LinearIsometry.inner_map_map] using (hVac.gram hYrep).congr fun i => by
      symm
      rw [Light.Lift.right]
      simpa only [star_one,Matrix.mul_one,Matrix.one_mul,Light.Lift.west,Light.Lift.east,one_kronecker_one]
        using Light.Lift.joint_eq (Surface.Patch.joint_eq_array b P Q i) 1 1 1 (Y i)
  apply le_of_tendsto ((hJoint.sub (hLeft.mul hRight)).norm)
  unfold CovBound at hc
  filter_upwards [hc] with i hi
  rw [← Light.Lift.product_expect]
  exact hi (star (X i)) (Y i) ((norm_star _).trans_le (hX i)) (hY i)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Decay
end
