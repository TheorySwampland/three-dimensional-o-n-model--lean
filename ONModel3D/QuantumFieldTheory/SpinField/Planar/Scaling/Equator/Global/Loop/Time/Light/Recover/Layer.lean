module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Recover.Joint
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Wave.Side

/-! # The two exterior tests in a common plane representation -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Recover

open Filter Ultra

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {A B : VonNeumannAlgebra H} {P Q : Patch} {U : Ultrafilter Index}
  {V : H →ₗᵢ[ℂ] Ultra.Space U Wave.Layer}

def Remote (U : Ultrafilter Index) (P : Patch) (Y : operators Wave.Layer) : Prop :=
  ∀ᶠ p in U, ∀ hs : P.bits p ⊆ Patch.total p, ∀ X, Commute (Y.val p) (Wave.onRegion hs X)

def Localized (U : Ultrafilter Index) (V : H →ₗᵢ[ℂ] Ultra.Space U Wave.Layer)
    (P : Patch) (A : VonNeumannAlgebra H) : Prop :=
  ∀ Y : operators Wave.Layer, Remote U P Y → pullback V (operator U Y) ∈ A.commutant

private theorem lift_commute {E : Index → Type*} [∀ p, NormedAddCommGroup (E p)]
    [∀ p, InnerProductSpace ℂ (E p)] [∀ p, CompleteSpace (E p)] (c : Wave.Chart U E Wave.Layer)
    (Y : operators E) {p : Index} (hp : c.good p)
    {X : E p →L[ℂ] E p} (h : Commute (Y.val p) X) :
    Commute ((c.lift Y).val p) ((c.iso p hp).conjStarAlgEquiv X) := by
  rw [c.lift_conj _ hp]
  exact h.map (c.iso p hp).conjStarAlgEquiv

variable (h : ∀ᶠ p : Index in U, P p.1 p.2.1 ∪ Q p.1 p.2.1 ⊆ Plane.layer p.2.1)

theorem Localized.west (ha : Localized U V P A) :
    Outside U (view (Wave.coords P Q h) V)
      (fun p => Wave.west (I := P.space p) ((P.remove Q).space p) (P.extra Q p)) A := by
  intro Y hy
  rw [pullback_lift]
  apply ha
  filter_upwards [h,hy] with p hp hY hs X
  rw [← Wave.permute_west (P.disjoint_bits Q p) (P.fits Q hp) hs]
  exact lift_commute (Wave.coords P Q h) Y (p := p) hp (hY X)

theorem Localized.east (hb : Localized U V (P.remove Q) B) :
    Outside U (view (Wave.coords P Q h) V)
      (fun p => Wave.east (J := (P.remove Q).space p) (P.space p) (P.extra Q p)) B := by
  intro Y hy
  rw [pullback_lift]
  apply hb
  filter_upwards [h,hy] with p hp hY hs X
  rw [← Wave.permute_east (P.disjoint_bits Q p) (P.fits Q hp) hs]
  exact lift_commute (Wave.coords P Q h) Y (p := p) hp (hY X)

include h in
theorem strong {Ω : H} (hv : V Ω = vector U Wave.state)
    {n : Index → ℕ} (hn : Tendsto n U atTop)
    (ha : Localized U V P A) (hb : Localized U V (P.remove Q) B) :
    Strong U (P.joint Q) Ω A B := by
  refine joint U (view (Wave.coords P Q h) V) hn (P.joint_eq_array Q) ?_ (ha.west h) (hb.east h)
  have he : view (Wave.coords P Q h) V Ω =
      vector U (Wave.vacuum (P.array Q) (P.array_trace Q)) := by
    apply (Wave.coords P Q h).unitary.injective
    rw [unitary_view,hv,Wave.coords_vacuum]
  rw [he]
  exact Wave.rep_vacuum _ _ _

theorem digits_atTop {l : Filter ℕ} (hu : (U : Filter Index) ≤ mesh l) :
    Tendsto (fun p : Index => p.2.2) U atTop := by
  apply tendsto_atTop.2
  intro k
  apply Eventually.filter_mono hu
  exact eventually_mesh.mpr (.of_forall fun _ => .of_forall fun _ => eventually_ge_atTop k)

include h in
theorem strong_mesh {Ω : H} {l : Filter ℕ} (hu : (U : Filter Index) ≤ mesh l)
    (hv : V Ω = vector U Wave.state)
    (ha : Localized U V P A) (hb : Localized U V (P.remove Q) B) :
    Strong U (P.joint Q) Ω A B :=
  strong h hv (digits_atTop hu) ha hb

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Recover
end
