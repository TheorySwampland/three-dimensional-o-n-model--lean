module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Contact.Split.Covariance
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Recover.Layer
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Contact.Split.Covariance

/-! Contractive finite readings of a common unitary preserve its vacuum variance. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Splitting

open Filter Matrix UniqueCFT.Entropy
open Light Light.Ultra Light.Recover
open Light.Lift (expect)
open scoped Topology Kronecker InnerProductSpace Matrix.Norms.L2Operator

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {Ω : H} {A B : VonNeumannAlgebra H} {a : H →L[ℂ] H}

theorem covBound_iff {l : Filter Index} {P Q : Patch} {ε : ℝ} : CovBound l P Q ε ↔
    ∀ᶠ i in l, ∀ (X : Matrix (P.space i) (P.space i) ℂ)
      (Y : Matrix ((P.remove Q).space i) ((P.remove Q).space i) ℂ), ‖X‖ ≤ 1 → ‖Y‖ ≤ 1 →
        ‖expect (P.joint Q i) (X ⊗ₖ Y) - expect (Mutual.product (P.joint Q i)) (X ⊗ₖ Y)‖ ≤ ε :=
  Iff.rfl

@[expose] def variance (Ω : H) (a : H →L[ℂ] H) : ℂ :=
  ⟪a Ω,a Ω⟫_ℂ - ⟪a Ω,Ω⟫_ℂ * ⟪Ω,a Ω⟫_ℂ

private theorem contractive_action {ι : Type*} {I K : ι → Type*}
    [∀ i, Fintype (I i)] [∀ i, Fintype (K i)] [∀ i, DecidableEq (I i)] [∀ i, DecidableEq (K i)]
    {U : Ultrafilter ι} {n : ι → ℕ} (hn : Tendsto n U atTop)
    {W : H →ₗᵢ[ℂ] Ultra.Space U (fun i => Wave.Space (I i) (K i))}
    (h : Outside U W (fun i => Wave.rows (A := I i) (K i)) A)
    (ha : a ∈ A) (hu : a ∈ unitary (H →L[ℂ] H)) :
    ∃ X : ∀ i, Matrix (I i) (I i) ℂ, ∃ hX : ∀ i, ‖X i‖ ≤ 1,
      operator U (rowSeq K X hX) (W Ω) = W (a Ω) := by
  obtain ⟨X,hX,hact⟩ := synchronize U hn (fun _ : Unit => W Ω) (fun _ : Unit => W (a Ω))
    (fun _ _ Z hz => exterior_invariant W
      (h (columnSeq I Z hz) (.of_forall fun i X => columns_commute (Z i) X)) ha hu Ω Ω)
  exact ⟨X,hX,(hact ()).1⟩

variable {P Q : Patch} {V : Ultrafilter Index} {l : Filter ℕ}
  {W : H →ₗᵢ[ℂ] Ultra.Space V Wave.Layer}

theorem variance_le (h : ∀ᶠ i : Index in V, P i.1 i.2.1 ∪ Q i.1 i.2.1 ⊆ Plane.layer i.2.1)
    (hV : (V : Filter Index) ≤ mesh l) (hv : W Ω = vector V Wave.state)
    (hA : Localized V W P A) (hB : Localized V W (P.remove Q) B)
    (ha : a ∈ A) (hb : a ∈ B) (hu : a ∈ unitary (H →L[ℂ] H))
    {ε : ℝ} (hc : CovBound V P Q ε) : ‖variance Ω a‖ ≤ ε := by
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
  have hZ : Z Ω = vector V (Wave.vacuum (P.array Q) (P.array_trace Q)) := by
    apply (Wave.coords P Q h).unitary.injective
    rw [unitary_view,hv,Wave.coords_vacuum]
  let w (i : Index) := (P.array Q i).map Complex.ofReal
  have hVac : Wave.Rep V w (Z Ω) := by
    rw [hZ]
    exact Wave.rep_vacuum _ _ _
  have hXrep : Wave.Rep V (fun i => Lift.west (X i) (w i)) (Z (a Ω)) := by
    rw [← hwest]
    exact hVac.west X hX
  have hYrep : Wave.Rep V (fun i => Lift.east (Y i) (w i)) (Z (a Ω)) := by
    rw [← heast]
    exact hVac.east Y hY
  let ρ := P.joint Q
  have hJoint : Tendsto (fun i => expect (ρ i) (star (X i) ⊗ₖ Y i)) V (𝓝 ⟪a Ω,a Ω⟫_ℂ) := by
    simpa only [LinearIsometry.inner_map_map] using (hXrep.gram hYrep).congr fun i => by
      symm
      simpa only [star_one,Matrix.mul_one,Matrix.one_mul,Lift.west,Lift.east,one_kronecker_one]
        using Lift.joint_eq (P.joint_eq_array Q i) (X i) 1 1 (Y i)
  have hLeft : Tendsto (fun i => expect (traceRight (ρ i)) (star (X i))) V (𝓝 ⟪a Ω,Ω⟫_ℂ) := by
    simpa only [LinearIsometry.inner_map_map] using (hXrep.gram hVac).congr fun i => by
      symm
      rw [Lift.left]
      simpa only [star_one,Matrix.mul_one,Matrix.one_mul,Lift.west,Lift.east,one_kronecker_one]
        using Lift.joint_eq (P.joint_eq_array Q i) (X i) 1 1 1
  have hRight : Tendsto (fun i => expect (traceLeft (ρ i)) (Y i)) V (𝓝 ⟪Ω,a Ω⟫_ℂ) := by
    simpa only [LinearIsometry.inner_map_map] using (hVac.gram hYrep).congr fun i => by
      symm
      rw [Lift.right]
      simpa only [star_one,Matrix.mul_one,Matrix.one_mul,Lift.west,Lift.east,one_kronecker_one]
        using Lift.joint_eq (P.joint_eq_array Q i) 1 1 1 (Y i)
  apply le_of_tendsto ((hJoint.sub (hLeft.mul hRight)).norm)
  rw [covBound_iff] at hc
  filter_upwards [hc] with i hi
  rw [← Lift.product_expect]
  exact hi (star (X i)) (Y i) ((norm_star _).trans_le (hX i)) (hY i)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Splitting
end
