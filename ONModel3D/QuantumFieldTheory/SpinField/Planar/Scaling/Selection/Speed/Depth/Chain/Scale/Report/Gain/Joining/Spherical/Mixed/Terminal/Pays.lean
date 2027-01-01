module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Terminal.Packet
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Select

/-! Join all siblings of an ordinary node. The output predicate
records an actual child containing each resulting item. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Terminal

open Finset Network.Flow Network.Flow.Mark
open QFTInfra.Foundation (Point)
open Critical (Spacing)
open scoped Classical

open Network
open Speed.Depth.Radial.Magnetic.Word
variable {κ J E : Type} [CommRing J] [SeminormedAddCommGroup E]
    {χ : J →+ E} {F : Frame κ} {b : Book κ}
    {L : Space J →ₗ[J] J} {D : Module.End J (κ → J)} {x y : Space J}
    {C H a r s : ℝ} {v w : Family} {U V W : Item → Prop}

variable [Fintype κ] [Algebra ℝ J]

variable {ι : Type} {I : Finset ι} {P : ι → Item → Prop} {f : ι → Space J}
    {p : ι → ℝ}

def Under (I : Finset ι) (P : ι → Item → Prop) (x : Item) := ∃ i ∈ I, P i x

theorem Ticket.merge (hf : Fit F) (hc : Rate χ C a)
    (ht : ∀ i ∈ I, Ticket b L D F χ C a (P i) (p i) (f i))
    (ha : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → ∀ x y, P i x → P j y → Apart F.protect F.ratio.val x y) :
    Ticket b L D F χ C a (Under I P) (∏ i ∈ I, p i) (∏ i ∈ I, f i) := by
  induction I using Finset.induction_on with
  | empty =>
    rw [prod_empty,prod_empty]
    exact Ticket.nil b L D hf hc _
  | @insert i I hi ih =>
    have he := mem_insert_self i I
    have hu : I ⊆ insert i I := subset_insert ..
    rw [prod_insert hi,prod_insert hi]
    refine (ht _ he).mul (ih (fun _ hj => ht _ (hu hj))
      (fun _ hj _ hk => ha _ (hu hj) _ (hu hk))) hf hc ?_ ?_ ?_
    · rintro x y hx ⟨j,hj,hy⟩
      exact ha _ he _ (hu hj) (ne_of_mem_of_not_mem hj hi).symm x y hx hy
    · exact fun x hx => ⟨i,he,hx⟩
    rintro x ⟨j,hj,hx⟩
    exact ⟨j,hu hj,hx⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Terminal
end

/-! Choose one admissible family in every linear continuation.
Taking the continuation after a projection keeps the full
multiplication order of the remaining marks. -/

noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Terminal

open Finset Network.Flow Network.Flow.Mark
open QFTInfra.Foundation (Point)
open Critical (Spacing)
open scoped Classical

open Network
open Speed.Depth.Radial.Magnetic.Word
variable {κ J E : Type} [CommRing J] [SeminormedAddCommGroup E]
    {χ : J →+ E} {F : Frame κ} {b : Book κ}
    {L : Space J →ₗ[J] J} {D : Module.End J (κ → J)} {x y : Space J}
    {C H a r s : ℝ} {v w : Family} {U V W : Item → Prop}

variable [Fintype κ] [Algebra ℝ J]

variable {ι : Type} {I : Finset ι} {P : ι → Item → Prop} {f : ι → Space J}
    {p : ι → ℝ}

local notation "T" => Ticket b L D F χ C a

def Pays (b : Book κ) (L : Space J →ₗ[J] J) (D : Module.End J (κ → J))
    (F : Frame κ) (χ : J →+ E) (C a : ℝ) (U : Item → Prop) (r : ℝ) (x : Space J) :=
  Selects χ x (Ticket b L D F χ C a U r) 1

theorem Ticket.pays (h : T U r x) : Pays b L D F χ C a U r x :=
  Selects.fixed h le_rfl

theorem Pays.along (h : Pays b L D F χ C a U r x) (W : Module.End J (Space J))
    (hq : ∀ y, T U r y → T V s (W y)) : Pays b L D F χ C a V s (W x) :=
  Selects.along h W hq

theorem Pays.mono (h : Pays b L D F χ C a U r x) (hr : r ≤ s)
    (hu : ∀ i, U i → V i) : Pays b L D F χ C a V s x := by
  intro O
  obtain ⟨y,hy,h'⟩ := h O
  exact ⟨y,hy.mono hr hu,h'⟩

theorem Pays.merge (hf : Fit F) (hc : Rate χ C a)
    (ht : ∀ i ∈ I, Pays b L D F χ C a (P i) (p i) (f i))
    (ha : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → ∀ x y, P i x → P j y → Apart F.protect F.ratio.val x y) :
    Pays b L D F χ C a (Under I P) (∏ i ∈ I, p i) (∏ i ∈ I, f i) := by
  intro O
  have he := Selects.product (s := I) (b := fun _ => 1)
    (R := fun i => T (P i) (p i)) (a := f) (χ := χ) (fun _ => zero_le_one) ht
  obtain ⟨_,⟨y,hy,rfl⟩,h⟩ := he O
  rw [prod_const_one] at h
  exact ⟨_,Ticket.merge hf hc hy ha,h⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Terminal
end
