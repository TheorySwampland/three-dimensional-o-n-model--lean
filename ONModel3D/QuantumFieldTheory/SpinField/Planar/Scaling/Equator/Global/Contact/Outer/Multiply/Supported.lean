module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Multiply.Away
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Hole.Rectangle.Piece

/-! A supported physical matrix is represented by a single family.
Two levels of the multiplication identity use line separation and
rectangular support, respectively. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Multiply

open Filter UniqueCFT.Entropy Loop.Time.Light Loop.Time.Light.Recover
open Loop.Time.Light.Plane (samplePoint rectangle)
open Loop.Time.Lower.Surface (fixed_test)
open Recovery.Plane.Hole.Rectangle (LineSeparated)
open Rows (patch patch_fit)
open MeasureTheory
open Equator.Plane.Bridge (Config)

variable {U : Ultrafilter ℕ} {V : Ultrafilter Index} {t : ℕ → ℝ}
    {A B D K : Set ℂ} {P Q : Patch}
    {X Y : Ultra.Space V Wave.Layer →L[ℂ] Ultra.Space V Wave.Layer}
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {S : H →ₗᵢ[ℂ] Ultra.Space V Wave.Layer} {M : VonNeumannAlgebra H}

def Supported (V : Ultrafilter Index) (t : ℕ → ℝ) (D : Set ℂ)
    (X : Ultra.Space V Wave.Layer →L[ℂ] Ultra.Space V Wave.Layer) : Prop :=
  ∃ (P : Patch) (hP : ∀ᶠ p in V, P.bits p ⊆ Patch.total p), X ∈ region V P hP ∧
    ∀ᶠ p : Index in V, ∀ x ∈ P p.1 p.2.1, samplePoint t p.1 x ∈ D

theorem Supported.of_on {Z : Ultra.operators Wave.Layer} (hz : Wave.On V P Z)
    (hp : ∀ᶠ p : Index in V, ∀ x ∈ P p.1 p.2.1, samplePoint t p.1 x ∈ D) :
    Supported V t D (Ultra.operator V Z) :=
  ⟨P,Eventually.mono hz fun _ h => h.1,⟨Z,hz,rfl⟩,hp⟩

theorem Supported.of_sites (hv : (V : Filter Index) ≤ mesh U)
    (hD : Sweep.Window D) (hx : X ∈ region V (patch (sites t alignedPose D)) (patch_fit hv _)) :
    Supported V t D X :=
  ⟨_,_,hx,.of_forall fun p x h => (fixed_test (t := t) hD p.1 p.2.1 x).mp h⟩

theorem Supported.mono (hx : Supported V t A X) (ha : A ⊆ D) : Supported V t D X := by
  obtain ⟨P,hp,hx,he⟩ := hx
  exact ⟨P,hp,hx,he.mono fun _ h x h' => ha (h x h')⟩

theorem Supported.star (hx : Supported V t A X) : Supported V t A (star X) := by
  obtain ⟨P,hp,hx,he⟩ := hx
  exact ⟨P,hp,Rows.region_star hx,he⟩

theorem Supported.away (hx : Supported V t A X)
    (hD : Sweep.Window D) (hd : Disjoint (closure D) (closure A)) : Away V t D X := by
  obtain ⟨P,hp,hx,he⟩ := hx
  exact Away.of_support hD hd he hx

theorem Supported.mul (hx : Supported V t A X) (hy : Supported V t B Y) :
    Supported V t (A ∪ B) (X*Y) := by
  obtain ⟨P,hP,hX,he⟩ := hx
  obtain ⟨Q,hQ,hY,hf⟩ := hy
  let R : Patch := fun i n => P i n ∪ Q i n
  have hu (p : Index) : R.bits p = P.bits p ∪ Q.bits p :=
    Equator.Plane.block_union _ _ _
  have hR : ∀ᶠ p in V, R.bits p ⊆ Patch.total p := by
    filter_upwards [hP,hQ] with p hp hQ'
    rw [hu]
    exact Finset.union_subset hp hQ'
  refine ⟨R,hR,(region V R hR).mul_mem (region_mono ?_ hX) (region_mono ?_ hY),?_⟩
  · exact .of_forall fun p => (hu p).symm ▸ Finset.subset_union_left
  · exact .of_forall fun p => (hu p).symm ▸ Finset.subset_union_right
  filter_upwards [he,hf] with p hp hq y hy
  exact (Finset.mem_union.mp hy).imp (hp y) (hq y)

theorem Supported.commute (hx : Supported V t A X) (hy : Supported V t B Y)
    (hd : Disjoint A B) : Commute X Y := by
  obtain ⟨P,hP,hX,he⟩ := hx
  obtain ⟨Q,hQ,hY,hf⟩ := hy
  refine region_commute ?_ hX hY
  filter_upwards [he,hf] with p hp hq
  exact Equator.Plane.block_disjoint _ (Finset.disjoint_left.mpr fun y hy h =>
    Set.disjoint_left.mp hd (hp y hy) (hq y h))

def Separates (S : H →ₗᵢ[ℂ] Ultra.Space V Wave.Layer) (t : ℕ → ℝ)
    (A B : Set ℂ) : Prop :=
  ∀ ⦃X Y⦄, Supported V t A X → Supported V t B Y →
    pullback S (X*Y) = pullback S X * pullback S Y

theorem Separates.mono {C : Set ℂ} (h : Separates S t A B) (hc : C ⊆ A) (hd : D ⊆ B) :
    Separates S t C D :=
  fun _ _ hx hy => h (hx.mono hc) (hy.mono hd)

theorem Separates.symm (h : Separates S t A B) : Separates S t B A := by
  intro X Y hx hy
  have hw := congrArg star (h hy.star hx.star)
  simpa only [← pullback_star,star_mul,star_star] using hw

theorem Local.prepend_separated {Z : Ultra.Space V Wave.Layer →L[ℂ] Ultra.Space V Wave.Layer}
    (hy : Local S M Y Z) (hx : pullback S X ∈ M)
    (hX : Supported V t A X) (hZ : Supported V t B Z) (hY : Supported V t K Y)
    (h : Separates S t A (B ∪ K)) : Local S M Y (X*Z) :=
  hy.prepend hx (h hX (hZ.mono Set.subset_union_left)) (h hX (hZ.mul hY))

def Lines (S : H →ₗᵢ[ℂ] Ultra.Space V Wave.Layer) (t : ℕ → ℝ) : Prop :=
  ∀ ⦃A B⦄, IsCompact A → IsCompact B → LineSeparated A B → Separates S t A B

def Boxes (S : H →ₗᵢ[ℂ] Ultra.Space V Wave.Layer) (t : ℕ → ℝ) : Prop :=
  ∀ ⦃a b : ℂ⦄ ⦃K : Set ℂ⦄, IsCompact K →
    Disjoint (Recovery.Plane.Local.rectangle a b) K →
    Separates S t (Recovery.Plane.Local.rectangle a b) K

theorem rectangle_eq (a b : ℂ) : Recovery.Plane.Local.rectangle a b = rectangle a b := by
  ext x
  rw [Loop.Time.Light.Plane.mem_rectangle]
  exact ⟨fun ⟨⟨h₁,h₂⟩,⟨h₃,h₄⟩⟩ => ⟨⟨h₁,h₃⟩,⟨h₂,h₄⟩⟩,
    fun ⟨⟨h₁,h₂⟩,⟨h₃,h₄⟩⟩ => ⟨⟨h₁,h₃⟩,⟨h₂,h₄⟩⟩⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Multiply
end
