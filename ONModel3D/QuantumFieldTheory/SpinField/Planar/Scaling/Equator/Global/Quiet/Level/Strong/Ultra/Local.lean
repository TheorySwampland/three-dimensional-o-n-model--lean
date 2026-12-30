module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Ultra.Operator
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Ultra.Representative
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Recover.Pullback
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Read.Align.Unitary

/-! Locality in an ultraproduct model. A physical unitary preserves
the exterior state uniformly in all contractions of the finite exterior,
even for an arbitrary physical vector. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Strong

open Filter Equator.Loop.Time.Light
open UniqueCFT.Entropy.PulseWord.Algebra (expect)
open scoped Topology InnerProductSpace

variable {ι : Type*} {E : ι → Type*} [∀ i, NormedAddCommGroup (E i)]
    [∀ i, InnerProductSpace ℂ (E i)] [∀ i, CompleteSpace (E i)] {U : Ultrafilter ι}
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {J : H →ₗᵢ[ℂ] Ultra.Space U E} {A : VonNeumannAlgebra H}
    {D : ∀ i, VonNeumannAlgebra (E i)}

/-- Every sequence of exterior operators compresses into the physical
commutant. -/
def Local (J : H →ₗᵢ[ℂ] Ultra.Space U E) (A : VonNeumannAlgebra H)
    (D : ∀ i, VonNeumannAlgebra (E i)) : Prop :=
  ∀ Z : Ultra.operators E, (∀ᶠ i in U, Z.val i ∈ (D i).commutant) →
    Recover.pullback J (Ultra.operator U Z) ∈ A.commutant

theorem Local.mono {B : VonNeumannAlgebra H} (h : Local J A D) (hb : B ≤ A) :
    Local J B D :=
  fun Z hZ => VonNeumannAlgebra.mem_commutant_iff.mpr fun b hb' =>
    VonNeumannAlgebra.mem_commutant_iff.mp (h Z hZ) b (hb hb')

theorem Local.close (h : Local J A D) {u : unitary (H →L[ℂ] H)} (hu : u.val ∈ A)
    {x : H} {X Y : Ultra.sections E} (hx : Ultra.vector U X = J x)
    (hy : Ultra.vector U Y = J (u.val x)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in U, Read.Align.Close (D i).commutant (Y.val i) (X.val i) ε := by
  classical
  have ha (i) : ∃ Z ∈ (D i).commutant, ‖Z‖ ≤ 1 ∧
      (‖expect (Y.val i) Z - expect (X.val i) Z‖ ≤ ε →
        Read.Align.Close (D i).commutant (Y.val i) (X.val i) ε) := by
    by_cases hc : Read.Align.Close (D i).commutant (Y.val i) (X.val i) ε
    · exact ⟨0,zero_mem _,by simp,fun _ => hc⟩
    have hb := hc
    unfold Read.Align.Close at hb
    push Not at hb
    obtain ⟨Z,hZ,hn,he⟩ := hb
    exact ⟨Z,hZ,hn,fun hz => (he.not_ge hz).elim⟩
  choose Z hZ hn he using ha
  let T : Ultra.operators E := ⟨Z,1,hn⟩
  have hh := Recover.exterior_invariant J (h T (.of_forall hZ)) hu u.property x x
  have ht := ((Ultra.matrix_element U T Y Y).sub (Ultra.matrix_element U T X X)).norm
  rw [hy,hx,hh,sub_self,norm_zero] at ht
  filter_upwards [ht.eventually_lt_const hε] with i hi
  exact he i hi.le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Strong
end
