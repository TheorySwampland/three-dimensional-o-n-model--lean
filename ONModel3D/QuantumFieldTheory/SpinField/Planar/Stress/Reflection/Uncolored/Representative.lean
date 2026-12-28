module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Band.Record

/-!
# Representatives for the clusters meeting the outer wall

Each such cluster chooses one of its boundary sites. Clusters that
miss the boundary can use a common sign. When at most one cluster
crosses, the common sign can be chosen to make all sites of the inner
wall reflect together.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Arm.Uncolored

open Construction

variable {A : Finset Site} {s L : ℕ} {ω : BondState A} {i : Fin 2}

/-- The same reflection is used on each open component, and a single
reflection is used on the entire inner wall. -/
structure Representatives (ω : BondState A) (i : Fin 2) (s L : ℕ) (q : Site → Site) : Prop where
  boundary : ∀ x, q x ∈ cubeWall L
  contact : ∀ x ∈ cubeWall L, connected ω i x (q x)
  linked : ∀ x y, connected ω i x y → q x = q y
  common : ∃ z, ∀ x ∈ cubeWall s, q x = z

theorem representatives (hL : (cubeWall L).Nonempty) (h : ¬ TwoCrossings s L ω i) :
    ∃ q : Site → Site, Representatives ω i s L q := by
  classical
  let C (x) : Set Site := {z | z ∈ cubeWall L ∧ connected ω i x z}
  let pick (a : Site) (u : Set Site) := if hu : u.Nonempty then hu.choose else a
  let q (a x : Site) := pick a (C x)
  have link (a x y) (he : connected ω i x y) : q a x = q a y := by
    have hc : C x = C y := by
      ext z
      exact ⟨fun hz => ⟨hz.1, Band.trans (Band.symm he) hz.2⟩,
        fun hz => ⟨hz.1, Band.trans he hz.2⟩⟩
    exact congrArg (pick a) hc
  have base (a) (ha : a ∈ cubeWall L) (hh : ∀ x ∈ cubeWall s, q a x = a) :
      Representatives ω i s L (q a) := by
    refine ⟨fun x => ?_, fun x hx => ?_, link a, a, hh⟩
    · by_cases hx : (C x).Nonempty
      · simpa only [q, pick, dite_eq_left hx] using hx.choose_spec.1
      · simpa only [q, pick, dite_eq_right hx] using ha
    · have hu : (C x).Nonempty := ⟨x, hx, Band.refl _ _ _⟩
      simpa only [q, pick, dite_eq_left hu] using hu.choose_spec.2
  by_cases hx : ∃ x ∈ cubeWall s, (C x).Nonempty
  · obtain ⟨x, hx, hc⟩ := hx
    refine ⟨_, base hc.choose hc.choose_spec.1 (fun y hy => ?_)⟩
    by_cases hd : (C y).Nonempty
    · have he : connected ω i x y := of_not_not fun hn => h ⟨x, hx, y, hy, hn, hc, hd⟩
      rw [← link _ x y he]
      simp only [q, pick, dite_eq_left hc]
    · simp only [q, pick, dite_eq_right hd]
  · obtain ⟨a, ha⟩ := hL
    refine ⟨_, base a ha (fun x hxs => ?_)⟩
    have hn : ¬ (C x).Nonempty := fun hs => hx ⟨x, hxs, hs⟩
    simp only [q, pick, dite_eq_right hn]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Arm.Uncolored
end
