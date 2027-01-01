module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Pocket.Seal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Terminal.Pays
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Terminal.Ring

/-! An open branch carries a ticket for the unconsumed diagram,
together with the exact physical regions used by earlier cuts. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Pocket

open Finset Network.Flow Network.Flow.Mark
open QFTInfra.Foundation (Point)
open Critical (Spacing)
open scoped Classical

open Network Mixed.Terminal
open Speed.Depth.Radial.Magnetic.Word
open QFTInfra.Foundation (radius)
open Real (exp)
variable {g : Graph} {z w : Atlas.Space}
  {K C H B d s η a r : ℝ} {A T : Section}
  {κ J E : Type} [Fintype κ] [CommRing J] [Algebra ℝ J] [SeminormedAddCommGroup E]
  {b : Book κ} {L : Space J →ₗ[J] J} {D : Module.End J (κ → J)}
  {F : Frame κ} {χ : J →+ E} {x y : Space J} {i j : Fin g.word.1}
  {ι : Type} {I : Finset ι} {f : ι → Fin g.word.1}


structure Account (g : Graph) (d B : ℝ) (i : Fin g.word.1) (A : Section) : Prop where
  valid : Valid A
  covered : Covered g A
  inside : ∀ r u, u ∈ A r → Inside g d B i r u

structure Batch (g : Graph) (d B : ℝ) (f : ι → Fin g.word.1) (I : Finset ι) (T : Section) : Prop where
  valid : Valid T
  covered : Covered g T
  inside : ∀ r u, u ∈ T r → ∃ j ∈ I, Inside g d B (f j) r u

def Keeps (g : Graph) (z : Atlas.Space) (F : Frame κ) (K : ℝ) (i : Fin g.word.1)
    (A : Section) (u : Item) :=
  At F K (g.place z) ((g.place z).2 i) u ∧ Live g z K F.ratio.val i A u

def Record (b : Book κ) (L : Space J →ₗ[J] J) (D : Module.End J (κ → J))
    (F : Frame κ) (χ : J →+ E) (C a : ℝ) (g : Graph) (z : Atlas.Space) (d s K η : ℝ)
    (i : Fin g.word.1) (r : ℝ) (x : Space J) :=
  ∃ A, Account g d F.ratio.val i A ∧
    Ticket b L D F χ C a (Keeps g z F K i A) (r*exp (η*paid A s)) x

def Bundle (b : Book κ) (L : Space J →ₗ[J] J) (D : Module.End J (κ → J))
    (F : Frame κ) (χ : J →+ E) (C a : ℝ) (g : Graph) (z : Atlas.Space) (d s K η : ℝ)
    (f : ι → Fin g.word.1) (I : Finset ι) (r : ℝ) (x : Space J) :=
  ∃ T, Batch g d F.ratio.val f I T ∧ Ticket b L D F χ C a
    (Under I (fun j => Keeps g z F K (f j) T)) (r*exp (η*paid T s)) x

theorem Batch.outer (ht : Batch g d B f I T)
    (hd : 4 ≤ d) (hb : 1 ≤ B) (hj : ∀ k ∈ I, g.Enclosed d B (f k) i) :
    Account g d B i T := by
  refine ⟨ht.valid,ht.covered,fun r u hu => ?_⟩
  obtain ⟨k,hk,hk'⟩ := ht.inside r u hu
  exact hk'.outer hd hb (hj k hk)

theorem Batch.reserveAt (ht : Batch g d B f I T)
    (hd : 4 ≤ d) (hb : 1 ≤ B) (hj : ∀ k ∈ I, g.Enclosed d B (f k) i)
    {R : ℝ} (hr : g.initialScale i ≤ R) : T ≤ Pocket.reserveAt g d B i R := by
  intro r u hu
  obtain ⟨k,hk,hk'⟩ := ht.inside r u hu
  obtain ⟨hr',ha⟩ := hk'.parent hd hb (hj k hk)
  rw [Pocket.reserveAt,clip,ite_eq_left (hr'.trans (div_le_div_of_nonneg_right hr two_pos.le))]
  exact ⟨ha,ht.covered r hu⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Pocket
end

/-! A physical separation makes the section charges additive, and
ensures that a neighbor's charge cannot intersect a live ball. -/

noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Pocket

open Finset Network.Flow Network.Flow.Mark
open QFTInfra.Foundation (Point)
open Critical (Spacing)
open scoped Classical

open Network Mixed.Terminal
open Speed.Depth.Radial.Magnetic.Word
open QFTInfra.Foundation (radius)
open Real (exp)
variable {g : Graph} {z w : Atlas.Space}
  {K C H B d s η a r : ℝ} {A T : Section}
  {κ J E : Type} [Fintype κ] [CommRing J] [Algebra ℝ J] [SeminormedAddCommGroup E]
  {b : Book κ} {L : Space J →ₗ[J] J} {D : Module.End J (κ → J)}
  {F : Frame κ} {χ : J →+ E} {x y : Space J} {i j : Fin g.word.1}
  {ι : Type} {I : Finset ι} {f : ι → Fin g.word.1}


variable {k l : ι} {u : Item}

theorem Batch.extend (ht : Batch g d B f I T) (ha : Account g d B (f k) A)
    (hd : 4 ≤ d) (hb : 1 ≤ B)
    (hh : ∀ l ∈ I, g.Separate d B (f k) (f l)) :
    Batch g d B f (insert k I) (A ⊔ T) ∧ Split A T := by
  have he : Split A T := by
    intro r
    apply Set.disjoint_left.mpr
    intro a h₁ h₂
    obtain ⟨l,hl,hl'⟩ := ht.inside r a h₂
    exact apart_paid hd hb (hh l hl) (ha.inside r a h₁) hl'
  refine ⟨⟨ha.valid.join ht.valid he,?_,?_⟩,he⟩
  · intro r a h
    rcases h with h|h
    · exact ha.covered r h
    exact ht.covered r h
  intro r a h
  rcases h with h|h
  · exact ⟨k,mem_insert_self ..,ha.inside r a h⟩
  obtain ⟨l,hl,hl'⟩ := ht.inside r a h
  exact ⟨l,mem_insert_of_mem hl,hl'⟩

omit [Fintype κ] in
theorem Batch.keep (ht : Batch g d F.ratio.val f I T) (hd : 4 ≤ d)
    (hh : ∀ l ∈ I, g.Separate d F.ratio.val i (f l)) (h : Keeps g z F K i A u) :
    Keeps g z F K i (A ⊔ T) u := by
  refine ⟨h.1,h.2.join hd F.ratio_ge ?_⟩
  intro r a ha
  obtain ⟨l,hl,hl'⟩ := ht.inside r a ha
  exact ⟨_,apart_swap (hh l hl),hl'⟩

omit [Fintype κ] in
theorem Account.keep (ha : Account g d F.ratio.val i A) (hd : 4 ≤ d)
    (hh : g.Separate d F.ratio.val i j) (h : Keeps g z F K j T u) :
    Keeps g z F K j (A ⊔ T) u := by
  rw [sup_comm]
  exact ⟨h.1,h.2.join hd F.ratio_ge (fun r a h' => ⟨_,hh,ha.inside r a h'⟩)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Pocket
end
