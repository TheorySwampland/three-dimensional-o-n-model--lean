module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Record.Contact.Frame

/-! The two excursions that can spoil a mark. After excluding
them, every common point near the mark must be on the two inner
segments, even when the replacement bridges have many revisits. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Record.Contact

variable {N s δ t : ℕ} {u v : Leg N} {x y z q : Site} {R L : ℝ}

/-- Late returns at the inner scale and on the replacement segment. -/
@[expose] def Bad (x : Site) (t δ : ℕ) (R L : ℝ) (u : Leg N) : Prop :=
  Return x (6 * δ) (L/2) u ∨ Return x (R + 10*t) δ u

theorem around_dist (hx : x ∈ around z (10*t)) : dist x z ≤ 10*t := by
  rw [dist_eq_norm]
  simpa using around_mem.mp hx

private theorem close (hf : Frame z s δ (outer z R u) (outer z R v))
    (hx : x ∈ around z (10*t)) (hy : y ∈ around z (10*t))
    (hd : 10*t ≤ δ) (hs : 4*δ ≤ s) (hu : ¬ Bad x t δ R L u) (hv : ¬ Bad y t δ R L v)
    (hq : q ∈ common u v) (he : dist q x ≤ (s:ℝ)/4) :
    dist q z ≤ 5*δ := by
  have hw : 10 * (t:ℝ) ≤ δ := by exact_mod_cast hd
  have hs' : 4 * (δ:ℝ) ≤ s := by exact_mod_cast hs
  obtain ⟨h₁,h₂⟩ := Finset.mem_inter.mp hq
  by_cases ha : q ∈ outer z R u
  · by_cases hb : q ∈ outer z R v
    · exact hf q ⟨ha,hb⟩ (by linarith only [dist_triangle q x z,he,around_dist hx,hw,hs'])
    have hm := middle_close h₂ hb (around_dist hy) (fun h => hv (.inr h))
    linarith only [dist_triangle q y z,hm,around_dist hy,hw,Nat.cast_nonneg (α := ℝ) δ]
  have hm := middle_close h₁ ha (around_dist hx) (fun h => hu (.inr h))
  linarith only [dist_triangle q x z,hm,around_dist hx,hw,Nat.cast_nonneg (α := ℝ) δ]

theorem clear (hf : Frame z s δ (outer z R u) (outer z R v))
    (hx : x ∈ around z (10*t)) (hy : y ∈ around z (10*t))
    (hd : 10*t ≤ δ) (hs : 4*δ ≤ s) (hl : 4 * (δ:ℝ) < L)
    (hu : ¬ Bad x t δ R L u) (hv : ¬ Bad y t δ R L v) :
    Clear x y ((s:ℝ)/4) L u v := by
  have hw : 10 * (t:ℝ) ≤ δ := by exact_mod_cast hd
  intro q hq he
  have h := close hf hx hy hd hs hu hv hq he
  constructor
  · apply inside_of_no_return (fun hg => hu (.inl hg))
    · rw [dist_self]; linarith only [hl,Nat.cast_nonneg (α := ℝ) δ]
    · linarith only [dist_triangle_right q x z,h,around_dist hx,hw]
  apply inside_of_no_return (fun hg => hv (.inl hg))
  · linarith only [dist_triangle_right y x z,around_dist hy,around_dist hx,hw,hl]
  · linarith only [dist_triangle_right q y z,h,around_dist hy,hw]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Record.Contact
