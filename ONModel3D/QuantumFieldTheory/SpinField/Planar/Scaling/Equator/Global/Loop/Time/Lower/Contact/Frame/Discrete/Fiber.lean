module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Contact.Frame.Discrete.Sample

/-! Positive label blocks transfer slice agreement and singleton completion to the table. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Frame

open MeasureTheory Set
open Recovery.Plane.Arm.Product (combine)
open scoped Classical

variable {X : Type*} [MeasurableSpace X] {P : Fin 4 → Measure X} {ℓ : Fin 4 → X → ℕ}
    [∀ i, IsProbabilityMeasure (P i)] {S : Set (Fin 4 → X)} {t : Table}

omit [MeasurableSpace X] in
private theorem lookup {I : Set (Fin 4)} {a : I → X} {b : ↥(Iᶜ) → X}
    {u : I → ℕ} {v : ↥(Iᶜ) → ℕ}
    (ha : ∀ i, ℓ i.val (a i) = u i) (hb : ∀ i, ℓ i.val (b i) = v i) :
    t (fun i => ℓ i (combine I a b i)) = t (combine I u v) := by
  rw [combine_labels, funext ha, funext hb]

theorem rectangle_at {I : Set (Fin 4)}
    (hmatch : ∀ᵐ b ∂Rows P Iᶜ, ∀ᵐ a ∂Rows P I,
      a ∈ fiber S I b ↔ t (fun i => ℓ i (combine I a b i)) = true)
    (hslice : SliceAgreement P S I)
    (u u' : ∀ i : I, Atom P ℓ i.val) (v v' : ∀ i : ↥(Iᶜ), Atom P ℓ i.val)
    (h₁ : t (combine I (fun i => (u i).val) (fun i => (v i).val)) = true)
    (h₂ : t (combine I (fun i => (u' i).val) (fun i => (v i).val)) = true)
    (h₃ : t (combine I (fun i => (u i).val) (fun i => (v' i).val)) = true) :
    t (combine I (fun i => (u' i).val) (fun i => (v' i).val)) = true := by
  obtain ⟨good,hgood,hagree⟩ := hslice
  obtain ⟨b,hb,hbg,hbm⟩ := exists_sample v (hgood.and hmatch)
  obtain ⟨b',hb',hb'g,hb'm⟩ := exists_sample v' (hgood.and hmatch)
  rcases hagree b hbg b' hb'g with he | hd
  · obtain ⟨a,ha,hba,hb'a,hea⟩ := exists_sample u' (hbm.and (hb'm.and he))
    have ha' := hba.mpr ((lookup (t := t) ha hb).trans h₂)
    exact (lookup ha hb').symm.trans (hb'a.mp (hea.mp ha'))
  · obtain ⟨a,ha,hba,hb'a,hda⟩ := exists_sample u (hbm.and (hb'm.and hd))
    exact (hda ⟨hba.mpr ((lookup (t := t) ha hb).trans h₁),
      hb'a.mpr ((lookup (t := t) ha hb').trans h₃)⟩).elim

private theorem rows_eval {I : Set (Fin 4)} (k : I) {F : Set X} (hF : MeasurableSet F) :
    Rows P I ((fun a => a k) ⁻¹' F) = P k.val F := by
  rw [Rows]
  exact (measurePreserving_eval (fun j : I => P j.val) k).measure_preimage hF.nullMeasurableSet

theorem complete_at (hℓ : ∀ i, Measurable (ℓ i)) (i : Fin 4)
    (hmatch : ∀ᵐ b ∂Rows P ({i} : Set (Fin 4))ᶜ, ∀ᵐ a ∂Rows P {i},
      a ∈ fiber S {i} b ↔ t (fun j => ℓ j (combine {i} a b j)) = true)
    (hpos : PositiveFibers P S i) (hatom : SingletonAtoms P ℓ S i)
    (v : ∀ j : ↥(({i} : Set (Fin 4))ᶜ), Atom P ℓ j.val) :
    ∃! n : Atom P ℓ i, t (combine {i} (fun _ => n.val) (fun j => (v j).val)) = true := by
  let I : Set (Fin 4) := {i}
  let k : I := ⟨i, mem_singleton i⟩
  obtain ⟨b,hb,hbm,hbp,hba⟩ := exists_sample v (hmatch.and (hpos.and hatom))
  obtain ⟨n,hn⟩ := hba
  have hc : Rows P I (fiber S I b) = Rows P I {a | ℓ i (a k) = n} :=
    measure_congr (Filter.eventuallyEqSet_iff.mpr hn)
  have hd : Rows P I {a | ℓ i (a k) = n} = P i {x | ℓ i x = n} :=
    rows_eval k ((measurableSet_singleton n).preimage (hℓ i))
  have hpositive : 0 < P i {x | ℓ i x = n} := by
    rw [← hd, ← hc]
    exact hbp
  have htest (m : Atom P ℓ i) :
      t (combine I (fun _ => m.val) (fun j => (v j).val)) = true ↔ m.val = n := by
    let w (j : I) : Atom P ℓ j.val := (show j.val = i from j.property).symm ▸ m
    have hw (j : I) : (w j).val = m.val := by
      obtain ⟨j,hj⟩ := j
      have he : j = i := hj
      subst j
      rfl
    obtain ⟨a,ha,hma,hna⟩ := exists_sample w (hbm.and hn)
    have hwa (j : I) : ℓ j.val (a j) = m.val := (ha j).trans (hw j)
    rw [← lookup (t := t) hwa hb, ← hma, hna, hwa k]
  exact ⟨⟨n,hpositive⟩, (htest _).mpr rfl, fun m hm => Subtype.ext ((htest m).mp hm)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Frame
end
